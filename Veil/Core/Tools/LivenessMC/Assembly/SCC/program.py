from pathlib import Path
HERE = Path(__file__).resolve().parent
ops = []
labels = {}
for line in (HERE / 'Program.txt').read_text().splitlines():
    line = line.strip()
    if line.endswith(':'):
        labels[line[:-1]] = len(ops)
    elif line:
        ops.append(line.split())


def reg(x):
    return x if x.isdecimal() else 'r.' + x


def expr(op):
    name, *args = op
    if name in ['mov', 'and', 'add']:
        dst, src = args
        value = {'mov': '', 'and': f'r.{dst} &&& ', 'add': f'r.{dst} + '}[name] + reg(src)
        return f'.calc (fun r => {{r with {dst} := {value}}})'
    if name in ['je', 'jne', 'js']:
        x, y, label = args
        test = {'je': f'{reg(x)} = {reg(y)}', 'jne': f'{reg(x)} ≠ {reg(y)}',
                'js': f'({reg(x)} - {reg(y)}).msb = true'}[name]
        return f'.branch (fun r => {test}) {labels[label]}'
    if name == 'jmp':
        return f'.jump {labels[args[0]]}'
    if name == 'load':
        dst, k, off = args
        return f'.load (fun r => addr r.b r.{k} {off}) (fun r w => {{r with {dst} := w}})'
    if name == 'store':
        k, off, src = args
        return f'.store (fun r => addr r.b r.{k} {off}) (fun r => r.{src})'
    assert name in ['edge', 'ret']
    return '.' + name


def emit(out):
    lines = ["module", "public import SccMachine", "@[expose] public section",
             "namespace GenericLasso.SCC", "set_option maxRecDepth 8192"]
    for i, op in enumerate(ops):
        lines.append(f"def op{i} : Op := {expr(op)}")
    lines.append("def program : List Op := [" + ", ".join(f"op{i}" for i in range(len(ops))) + "]")
    lines.append("end GenericLasso.SCC")
    (out / 'SccProgram.lean').write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    import sys
    emit(Path(sys.argv[1]))
