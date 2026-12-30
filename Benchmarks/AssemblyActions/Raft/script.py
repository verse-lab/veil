"""Render a controller syntax tree. The Lean proofs check the lowering
against the executable's Kraken program, independently of this renderer.
"""

import ast


def address(slots, expr):
    base = value(slots, expr.value)
    if isinstance(expr.slice, ast.Constant):
        return base, 8 * expr.slice.value
    index = value(slots, expr.slice)
    return f'(.add {base} (.shl {index} 3))', 0


def value(slots, expr):
    if isinstance(expr, ast.Name):
        return '.runtime' if expr.id == 'runtime' else f'(.slot {slots[expr.id]})'
    if isinstance(expr, ast.Constant):
        return f'(.const {expr.value})'
    if isinstance(expr, ast.Subscript):
        base, off = address(slots, expr)
        return f'(.load {base} {off})'
    if isinstance(expr, ast.BinOp):
        lhs = value(slots, expr.left)
        if isinstance(expr.op, (ast.LShift, ast.RShift)):
            left = isinstance(expr.op, ast.LShift)
            k = expr.right.value
            if left and k == 1:
                return f'(.double {lhs})'
            return f'(.{"shl" if left else "shr"} {lhs} {k})'
        add = isinstance(expr.op, ast.Add)
        if isinstance(expr.right, ast.Constant) and expr.right.value < 4096:
            return f'(.{"plus" if add else "minus"} {lhs} {expr.right.value})'
        return f'(.{"add" if add else "sub"} {lhs} {value(slots, expr.right)})'
    raise ValueError(ast.dump(expr))


def assign(slots, target, rhs):
    if isinstance(target, ast.Name):
        return f'.assign {slots[target.id]} {value(slots,rhs)}'
    base, off = address(slots, target)
    return f'.poke {base} {off} {value(slots,rhs)}'


def call(slots, name, args, dst):
    results = '.none'
    if dst:
        if isinstance(dst, ast.Tuple):
            x, y = dst.elts
            results = f'(.two {slots[x.id]} {slots[y.id]})'
        else:
            results = f'(.one {slots[dst.id]})'
    params = ', '.join(value(slots,e) for e in args)
    return f'.call "{name}" [{params}] {results}'


def render(entries):
    declarations, names = [], []
    for i in range(0, len(entries), 32):
        names.append(f'part{i//32}')
        body = ',\n  '.join(entries[i:i+32])
        declarations.append(f'def {names[-1]} : List Command := [\n  {body}]')
    declarations.append('def script : List Command := ' + ' ++ '.join(names))
    return '\n\n'.join(declarations)


def source(entries):
    return f'''module

public import ControllerFlow

@[expose] public section

namespace RaftController.Model

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

{render(entries)}

theorem fits : script.all Command.fits = true := by decide +kernel

end RaftController.Model
'''


def verify(arch, start, stop):
    return f'''module

public import ControllerLower
public import ControllerModel
public import RaftProgram

@[expose] public section

namespace RaftController.{arch}
open GenericLace.Native.{arch} Model

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

local notation "image" => prog LaceImage.code

theorem provider_image : linked image {start} script :=
  ⟨(image).drop {stop},by decide +kernel⟩

#print axioms provider_image

end RaftController.{arch}
'''
