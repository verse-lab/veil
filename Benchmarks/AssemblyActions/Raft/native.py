"""Generate the Raft provider in the instruction subset shared by both ISAs.

The input uses Python's parser for convenience. It only admits unsigned
word arithmetic, memory loads/stores, conditional branches, fixed labels
and calls to the linked kernels. It never evaluates model expressions in
Python. Local slots are addressed from the model context. Pointer arithmetic
counts bytes, array indices count 64-bit words. Shift constants and field
offsets are immediate instructions.
"""
import ast
import script
from pathlib import Path


class Assembly:
    def __init__(self, arch):
        self.x = arch == 'X64'
        self.regs = (['%rdi','%rsi','%rdx','%rcx','%r8','%r9','%rax','%r10']
                     if self.x else [f'x{i}' for i in range(8)])
        self.ctx, self.rt = ('%r11','%r15') if self.x else ('x11','x28')
        self.slots = {'n':0, 'maxRequests':8, 'scratch':16, 'endScratch':24}
        self.lines = []
        self.serial = 0
        self.commands = []

    def fresh(self):
        self.serial += 1
        return f'raft_branch_{self.serial}'

    def label(self, name):
        if name != 'model_next':
            self.commands.append(f'.label "{name}"')
        self.lines.append(name+':')

    def op(self, x, arm):
        self.lines.append('  '+(x if self.x else arm))

    def mov(self, dst, src):
        if dst != src:
            self.op(f'movq {src}, {dst}',f'mov {dst}, {src}')

    def imm(self, i):
        if not 0 <= i < 65536:
            raise ValueError(f'Immediate out of range {i}')
        return ('$' if self.x else '#')+str(i)

    def transfer(self, reg, base, off=0, store=False):
        if not 0 <= off < 32768 or off % 8:
            raise ValueError(off)
        x = f'{off or ""}({base})'
        a = f'[{base}, #{off}]' if off else f'[{base}]'
        if store:
            self.op(f'movq {reg}, {x}',f'str {reg}, {a}')
        else:
            self.op(f'movq {x}, {reg}',f'ldr {reg}, {a}')

    def calc(self, op, dst, other):
        self.op(f'{op}q {other}, {dst}',f'{op} {dst}, {dst}, {other}')

    def shift(self, reg, left, k):
        if k == 1 and left:
            self.calc('add',reg,reg)
        else:
            self.op(f'{"shl" if left else "shr"}q ${k}, {reg}',
                    f'orr {reg}, xzr, {reg}, {"lsl" if left else "lsr"} #{k}')

    def address(self, expr, i):
        base = self.regs[i]
        self.eval(expr.value,i)
        if isinstance(expr.slice, ast.Constant):
            return base, 8*expr.slice.value
        self.eval(expr.slice,i+1)
        self.shift(self.regs[i+1],True,3)
        self.calc('add',base,self.regs[i+1])
        return base,0

    def eval(self, expr, i):
        dst = self.regs[i]
        if isinstance(expr,ast.Name):
            if expr.id == 'runtime':
                self.mov(dst,self.rt)
            else:
                self.transfer(dst,self.ctx,self.slots[expr.id])
        elif isinstance(expr,ast.Constant):
            self.mov(dst,self.imm(expr.value))
        elif isinstance(expr,ast.Subscript):
            self.transfer(dst,*self.address(expr,i))
        elif isinstance(expr,ast.BinOp):
            self.eval(expr.left,i)
            if isinstance(expr.op,(ast.LShift,ast.RShift)):
                self.shift(dst,isinstance(expr.op,ast.LShift),expr.right.value)
            else:
                op = {ast.Add:'add',ast.Sub:'sub'}[type(expr.op)]
                if isinstance(expr.right,ast.Constant) and expr.right.value<4096:
                    other = self.imm(expr.right.value)
                else:
                    self.eval(expr.right,i+1)
                    other = self.regs[i+1]
                self.calc(op,dst,other)
        else:
            raise ValueError(ast.dump(expr))

    def store(self, expr, reg):
        if isinstance(expr,ast.Name):
            idx = self.slots.setdefault(expr.id,len(self.slots)*8)
            self.transfer(reg,self.ctx,idx,True)
        elif isinstance(expr,ast.Subscript):
            self.transfer(reg,*self.address(expr,2),True)
        else:
            raise ValueError(ast.dump(expr))

    def jump(self, dest):
        self.commands.append(f'.jump "{dest}"')
        self.op(f'jmp {dest}',f'b {dest}')

    def test(self, expr, target, yes=True):
        if isinstance(expr,ast.BoolOp):
            short = (isinstance(expr.op,ast.Or) == yes)
            end = self.fresh()
            for item in expr.values[:-1]:
                self.test(item, target if short else end, yes if short else not yes)
            self.test(expr.values[-1],target,yes)
            if not short:
                self.label(end)
            return
        a, b = self.regs[:2]
        op = ast.NotEq
        if isinstance(expr,ast.Compare):
            [other], [relation] = expr.comparators, expr.ops
            op = type(relation)
            left = expr.left
            self.eval(expr.left,0)
            self.eval(other,1)
        else:
            left, other = expr, ast.Constant(0)
            self.eval(expr,0)
            self.mov(b,self.imm(0))
        self.op(f'cmpq {b}, {a}',f'sub {a}, {a}, {b}')
        shadow = ''
        sign = op in (ast.Lt,ast.GtE)
        if sign:
            yes = yes == (op is ast.Lt)
            take = yes
            shadow = '' if yes else self.fresh()
            if self.x:
                if yes:
                    self.lines.append(f'  js {target}')
                else:
                    self.lines.extend([f'  js {shadow}',f'  jmp {target}',shadow+':'])
            else:
                self.shift(a,False,63)
                self.lines.append(f'  {"cbnz" if yes else "cbz"} {a}, {target}')
        elif op in (ast.Eq,ast.NotEq):
            zero = take = yes == (op is ast.Eq)
            self.op(f'{"jz" if zero else "jnz"} {target}',
                    f'{"cbz" if zero else "cbnz"} {a}, {target}')
        else:
            raise ValueError(ast.dump(expr))
        self.commands.append(f'.branch {script.value(self.slots,left)} {script.value(self.slots,other)} '
                             f'{str(sign).lower()} {str(take).lower()} "{target}" "{shadow}"')

    def call(self, expr, out):
        name = expr.func.id
        args = expr.args
        a, b, c, d = self.regs[:4]
        if name in ('label','jump'):
            getattr(self,name)(args[0].id)
        elif name == 'space':
            # Scratch allocation fails before exposing an incomplete candidate.
            self.eval(ast.Name('free'),0)
            self.store(out,a)
            self.eval(args[0],1)
            self.shift(b,True,3)
            self.calc('add',a,b)
            self.store(ast.Name('free'),a)
            self.test(ast.parse('endScratch < free',mode='eval').body,'model_overflow')
            self.commands[-1] = (f'.alloc {self.slots[out.id]} {self.slots["free"]} '
                                 f'{self.slots["endScratch"]} {script.value(self.slots,args[0])}')
        elif name == 'copy':
            for j,arg in enumerate(args):
                self.eval(arg,j)
            top, end = self.fresh(), self.fresh()
            operands = ' '.join(script.value(self.slots,e) for e in args)
            self.commands.append(f'.copy {operands} "{top}" "{end}"')
            self.lines.append(top+':')
            if self.x:
                self.lines.extend([f'  cmpq $0, {c}',f'  jz {end}'])
            else:
                self.lines.append(f'  cbz {c}, {end}')
            self.transfer(d,b)
            self.transfer(d,a,store=True)
            self.calc('add',a,self.imm(8))
            self.calc('add',b,self.imm(8))
            self.calc('sub',c,self.imm(1))
            self.op(f'jmp {top}',f'b {top}')
            self.lines.append(end+':')
        elif name == 'span':
            operands = ' '.join(script.value(self.slots,e) for e in args)
            self.commands.append(f'.span {self.slots["write"]} {self.slots["words"]} {operands}')
            self.eval(ast.Name('write'),0)
            self.eval(args[0],1)
            self.eval(args[1],2)
            self.transfer(b,a,store=True)
            self.transfer(c,a,8,True)
            self.calc('add',a,self.imm(16))
            self.store(ast.Name('write'),a)
            self.eval(ast.Name('words'),1)
            self.calc('add',b,c)
            self.store(ast.Name('words'),b)
        elif name.startswith('raft_'):
            for j,arg in enumerate(args):
                self.eval(arg,j)
            self.op(f'call {name}_entry',f'bl {name}_entry')
            self.transfer(self.ctx,self.rt,96)
            if out is not None:
                outs = out.elts if isinstance(out,ast.Tuple) else [out]
                for dst,reg in zip(outs,['%rax','%rdx'] if self.x else ['x0','x1']):
                    self.store(dst,reg)
            self.commands.append(script.call(self.slots,name,args,out))
        else:
            raise ValueError(name)

    def block(self, body):
        for st in body:
            try:
                if isinstance(st,ast.Assign):
                    [dst] = st.targets
                    if isinstance(st.value,ast.Call):
                        self.call(st.value,dst)
                    else:
                        self.eval(st.value,0)
                        self.store(dst,self.regs[0])
                        self.commands.append(script.assign(self.slots,dst,st.value))
                elif isinstance(st,ast.Expr) and isinstance(st.value,ast.Call):
                    self.call(st.value,None)
                elif isinstance(st,ast.If):
                    fail, end = self.fresh(), self.fresh()
                    self.test(st.test,fail,False)
                    self.block(st.body)
                    if st.orelse:
                        self.jump(end)
                    self.label(fail)
                    if st.orelse:
                        self.block(st.orelse)
                        self.label(end)
                elif isinstance(st,ast.While) and not st.orelse:
                    start, end = self.fresh(), self.fresh()
                    self.label(start)
                    self.test(st.test,end,False)
                    self.block(st.body)
                    self.jump(start)
                    self.label(end)
                else:
                    raise ValueError(ast.dump(st))
            except Exception:
                print(f'Error generating model line {st.lineno}',flush=True)
                raise

    def emit(self):
        self.label('model_next')
        self.mov(self.ctx,self.regs[0])
        self.block(ast.parse(Path(__file__).with_name('Raft.model').read_text()).body)
        if len(self.slots)>256:
            raise ValueError('model context too small')
        return '\n'.join(self.lines)+'\n'
