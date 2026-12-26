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
