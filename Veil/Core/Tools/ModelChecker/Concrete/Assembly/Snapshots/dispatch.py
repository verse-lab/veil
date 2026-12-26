"""Compose a single linked Lace image with an assembly snapshot model."""
from pathlib import Path
import intern
import image
import library

HERE = Path(__file__).resolve().parent


def prefix(isa):
    return image.quotation(library.GENERIC / f'Code{isa}.lean', 'fixed')


def wrapper(isa):
    return image._actions(HERE / f'Dispatch{isa}.s',isa)


def provider(isa, model, routines):
    return wrapper(isa) + model + ''.join(
        alias + ':\n' + body for alias, _, body in routines)


def program(isa, model, routines):
    """Use local call targets to avoid indirection via the PLT. Each
    public ELF symbol starts at the same address as its local label."""
    text = '.text\n.balign 4\n.globl lace\n.type lace,%function\n'
    text += prefix(isa) + wrapper(isa) + model
    for alias,name,body in routines:
        text += (f'.globl {name}\n.type {name},%function\n{alias}:\n' +
                 body + f'.size {name},.-{name}\n')
    return text + '.size lace,.-lace\n.section .note.GNU-stack,"",%progbits\n'


def interner(isa):
    return ('intern_entry','lace_intern',intern.body(isa))


def embeddings(isa, model, routines, symbols):
    """Prove that the standalone ABI calls run in the full Kraken program.

    symbols maps each verified ELF symbol to its Lean image namespace.
    The kernel checks the decomposition, label closure, address and every
    instruction width before it accepts the lifted call spec.
    """
    lines = (prefix(isa) + provider(isa, model, routines)).splitlines()
    widths = ('LaceImage.widths' if isa == 'X64' else
              '((big).map fun d => match d with | .instr _ => 4 | _ => 0)')
    imports = ''.join(f'public import {mod}\n' for mod in symbols.values())
    result = f'''module
public import LaceImage
public import Embedding
{imports}
@[expose] public section
open GenericLace.Native.{isa} GenericLace.Native.Snapshots.{isa}

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
attribute [local instance] LaceImage.layout
local notation "big" => prog LaceImage.code

private theorem measured : (big).mapIdx (fun i _ => LaceImage.layout.size i) =
    {widths} := by decide +kernel
'''
    for name,mod in symbols.items():
        idx = lines.index(name + ':')
        result += f'''
attribute [local instance] {mod}.layout in
theorem {mod}.embedded : Embedded {mod}.code big "{name}" := by
  exact linked {mod}.code big "{name}" ((big).take {idx})
    ((big).drop ({idx} + {mod}.code.length))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    measured (by decide +kernel) (by decide +kernel)
'''
    return result


def prove_embeddings(isa, model, routines, symbols, out, paths):
    for module, text in [('Embedding', intern.render(isa, 'Embedding')),
                         ('LinkedImage', embeddings(isa, model, routines, symbols))]:
        source = out / (module + '.lean')
        source.write_text(text)
        library.compile_module(source, out, paths, quiet=True)


def render(isa, module):
    """Render proof modules for the model-independent jump wrapper."""
    import re
    source = (HERE / (module + '.lean.in')).read_text()
    x = isa == 'X64'
    regs = (('rdi','rsi','rdx','rcx','r8','r9','r10','r11','rax') if x
            else tuple(f'X{i}' for i in range(9)))
    for i,reg in enumerate(regs):
        source = source.replace(f'@R{i}@',reg)
    source = source.replace('@ISA@',isa).replace('@CPU@','X64' if x else 'AArch64')
    source = source.replace('@ABI@','SysV' if x else 'AAPCS64')
    body = wrapper(isa) + 'model_next:\n'
    lines = (prefix(isa) + body).splitlines()
    source = source.replace('@WRAPPER@',body)
    source = re.sub(r'@pc:(\w+)@', lambda m:str(lines.index(m[1]+':')), source)
    return re.sub(r'@\{(.*?)\|(.*?)\}@',lambda m:m[1] if x else m[2],source,flags=re.DOTALL)


def prove_wrapper(isa, out, paths):
    for module in ['DispatchRestore','DispatchSave','DispatchEntry','DispatchInvoke',
                   'DispatchAdopt','DispatchEmit','DispatchLink','DispatchImage','DispatchQuery','CallSite']:
        source = out / (module + '.lean')
        source.write_text(render(isa, module))
        library.compile_module(source, out, paths, quiet=module not in {'DispatchLink','DispatchImage','DispatchQuery'})


def prove_storage(isa, out, paths):
    """Prove the FIFO theorem with a growing interner and model scratch."""
    library.compile_module(HERE / 'Storage.lean', out, paths, quiet=True)
    for module in ['DispatchStorage','DispatchOnline']:
        source = out / (module + '.lean')
        source.write_text(render(isa, module))
        library.compile_module(source, out, paths, quiet=module != 'DispatchOnline')
