"""Inline the three action loops in paxos_expand. One byte image is used
for every path of the proof and the native test."""
from pathlib import Path
import sys
import re
import os
import subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "Veil/Core/Tools/Assembly"))
import image
import library


def code(arch):
    x = arch == 'X64'
    def read(name):
        return image._actions(HERE / arch / (name + '.s'), arch)
    def jump(name):
        return ('  jmp ' if x else '  b ') + name + '\n'
    def through(name, last):
        return read(name).split('\n' + last + ':')[0] + '\n' + last + ':\n'
    respond = through('responses', 'response_done') + jump('response_end')
    request = through('request', 'request_done') + jump('request_end')
    vote = through('allowed', 'deny') + jump('selection_next') + 'allow:\n' + jump('allow_expand')
    # In the controller, label and value are in the live domain cursors.
    # The two membership arrays have equal stride and identical key order.
    # Calculate the address of the matching quorum entry from the current
    # selection entry and the difference of the two array bases.
    edits = [
        ('movq 16(%rdi), %rsi', 'movq 8(%rbp), %rsi'),
        ('movq 32(%rdi), %r10', 'movq 8(%r13), %r10'),
        ('movq 32(%rdi), %r11', 'movq 8(%r13), %r11'),
        ('movq 40(%rdi), %r11', 'movq 8(%r14), %r11'),
        ('movq 16(%rsi), %rcx', 'movq 8(%r15), %r11\n  movq 8(%rbp), %r10\n  subq %r10, %r11\n  addq %rsi, %r11\n  movq 8(%r11), %rcx'),
        ('addq $24, %rsi', 'addq $16, %rsi'),
    ] if x else [
        ('ldr x1, [x0, #16]', 'ldr x1, [x24, #8]'),
        ('ldr x6, [x0, #32]', 'ldr x6, [x21, #8]'),
        ('ldr x7, [x0, #32]', 'ldr x7, [x21, #8]'),
        ('ldr x7, [x0, #40]', 'ldr x7, [x22, #8]'),
        ('ldr x3, [x1, #16]', 'ldr x7, [x23, #8]\n  ldr x6, [x24, #8]\n  sub x7, x7, x6\n  add x7, x7, x1\n  ldr x3, [x7, #8]'),
        ('add x1, x1, #24', 'add x1, x1, #16'),
    ]
    for old, new in edits:
        assert vote.count(old) == 1, old
        vote = vote.replace(old, new)
    return read('expand') + respond + request + vote


def build(arch, out, cross, protocol=None):
    asm, exe = out / 'expand.s', out / 'expand'
    body = code(arch)
    asm.write_text('.text\n.balign 4\n.globl paxos_expand\n.type paxos_expand,%function\n' +
                   body + '.size paxos_expand,.-paxos_expand\n' +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ['-O2', '-Wall', '-Wextra', '-Werror', '-fuse-ld=lld']
    if cross:
        flags.extend(['--target=aarch64-linux-gnu', f'--sysroot={cross}',
                      f"--gcc-toolchain={cross / 'usr'}", '-static'])
    subprocess.run(['clang', *flags, asm, HERE / 'ExpandTest.c', '-o', exe], check=True)
    image.bind(arch, protocol or exe, out, 'paxos_expand', body, asm)
    source = out / 'LaceImage.lean'
    (out / 'ExpandImage.lean').write_text(source.read_text().replace('LaceImage','ExpandImage'))
    return exe


def render(arch, module):
    """Render common step proofs once at the offsets in the fused image."""
    x = arch == 'X64'
    regs = (("rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rax", "rbx", "r12",
             "r13", "r14", "r15", "rbp", "rsp") if x else
            tuple(f"X{i}" for i in [*range(9), *range(19,25)]) + ("SP",))
    if module in ('FusedResponses', 'FusedRequest', 'FusedReply', 'FusedAllowed'):
        name = module[5:]
        text = (HERE / f"{name}Proof.lean.in").read_text()
        text = text.replace("PaxosNative.@ISA@", "PaxosNative.@ISA@.Fused")
        text = re.sub("(Request|Responses|Allowed)Image", "ExpandImage", text)
        if name == 'Responses':
            text = text.split('/-- All configurations')[0]
        if name == 'Request':
            text = text.split('/-- Duplicate detection')[0].replace('addrOf 0⟩', 'addrOf @pc:paxos_request@⟩')
        if name == 'Allowed':
            text = text.split('private theorem one')[0].replace('import ReplyProof','import FusedReply')
        # In the fused program the candidate ballot and value reside at
        # the two domain cursors, instead of in a separate Query record.
        if name in ('Reply', 'Allowed'):
            text = text.replace('(q+32)', '(orig.regs.@L@.toBitVec+8)').replace(
                '(q+40)', '(orig.regs.@V@.toBitVec+8)')
            for source, reg in [('ct','v'), ('cbal','l'), ('cb','l')]:
                a = 'simp (config := {zetaDelta := true}) [hq]; exact ' + source + '\n'
                b = 'simp (config := {zetaDelta := true}); rw [frame_' + reg + ' fr]; exact ' + source + '\n'
                text = text.replace(a, b)
            if name == 'Reply':
                text = text.replace('def Base', (HERE / 'Cursor.lean.in').read_text() + '\ndef Base')
        if name != 'Reply':
            text += (HERE / (module + '.lean.in')).read_text()
    else:
        text = (HERE / (module + '.lean.in')).read_text()
    if module == 'InsertCompare':
        # The same lexicographic branch proof at five different offsets.
        template = (HERE / 'InsertField.lean.in').read_text()
        fields = [('tag',0), ('acc',16), ('bal',8), ('prior',24), ('value',32), ('equal',0)]
        proofs = []
        for (f, off), (nxt, _) in zip(fields, fields[1:]):
            a,b = ('rank op','rank x') if f == 'tag' else ('op.'+f,'x.'+f)
            proofs.append(template.replace('@NAME@',f).replace('@NEXT@',nxt)
                          .replace('@OFF@','+'+str(off) if off else '')
                          .replace('@A@',a).replace('@B@',b)
                          .replace('@NUM@',('@{12|10}@' if f=='tag' else '2'))
                          .replace('@RANK@',', rank' if f=='tag' else ''))
        text = text.replace('-- @FIELDS@','\n'.join(proofs))
    for key, reg in zip([*(f'R{i}' for i in range(9)), 'H','D','L','V','Q','C','SP'],regs,strict=True):
        text = text.replace(f'@{key}@',reg)
    text = text.replace("@ISA@",arch).replace("@CPU@", "X64" if x else "AArch64")
    text = text.replace("@ABI@", "SysV" if x else "AAPCS64")
    lines = code(arch).splitlines()
    if module.startswith("Control"):
        import protocol
        model, routines = protocol.program(arch)
        lines = (protocol.dispatch.prefix(arch)+protocol.dispatch.wrapper(arch)+model).splitlines()
        text = text.replace('@MODEL@',model.split("model_next:\n",1)[1])
        calls = [i for i,line in enumerate(lines) if i > lines.index("model_next:")
                 and line.strip().startswith(("call ","bl "))]
        for name,offset in zip(("copy","check","expand","maps","insert"),calls,strict=True):
            text = text.replace(f'@call:{name}@',str(offset))
        lines = (protocol.dispatch.prefix(arch)+protocol.dispatch.provider(
            arch,model,routines)).splitlines()
        text = text.replace('@CTX@','r15' if x else 'X28')
        text = text.replace('@RET@','rax' if x else 'X0')
    for name in ['maps', 'insert', 'consistent']:
        if module.lower().startswith(name):
            lines = image._actions(HERE / arch / (name+'.s'), arch).splitlines()
    text = re.sub(r"@pc:(\w+)@", lambda m: str(lines.index(m[1] + ":")), text)
    return re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if x else m[2], text, flags=re.DOTALL)


def verify(arch, root, paths, cross, qemu, protocol=None):
    out = root / (arch + 'Expand')
    out.mkdir()
    paths = os.pathsep.join([str(out), str(root), paths])
    exe = build(arch, out, cross, protocol)
    subprocess.run([*([qemu] if cross else []), exe], check=True)
    library.compile_module(out / 'ExpandImage.lean', out, paths, quiet=True)
    for name in ('FusedResponses', 'FusedRequest', 'FusedReply', 'FusedAllowed', 'Carry', 'Single', 'Domain', 'Moves', 'Cases', 'Fresh', 'Cover', 'Coverage', 'Iterate', 'Enter', 'Exit', 'ExpandLink', 'FusedAudit'):
        source = out / (name + '.lean')
        source.write_text(render(arch, name))
        library.compile_module(source, out, paths, quiet=name != 'FusedAudit')
