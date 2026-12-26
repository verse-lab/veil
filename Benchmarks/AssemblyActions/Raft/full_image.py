"""Generate and prove a complete ELF encoding in bounded-size segments.

Kraken still sees a single program, with the original addresses and global
labels. The proof checks each chunk at its linked PC, then concatenates the
results with the append theorem and proves the original encoding equality.
"""
import ast
import json
import re


def number(s):
    n = 0
    for c in s:
        n = n*128 + ord(c)
    return n


def expanded(template, prefix, arch):
    x = arch == "X64"
    head, rest = template.split('def code : Program := ⸨prog|\n')
    body, rest = rest.split('⸩')
    head = head.replace("import Kraken.", f"public import Image{arch}\nimport Kraken.")
    result = head.replace('maxRecDepth 8192','maxRecDepth 65536')
    result = result.replace('maxHeartbeats 4000000','maxHeartbeats 30000000')
    lines = body.splitlines()
    chunks = [prefix.splitlines()] + [lines[i:i+128] for i in range(0,len(lines),128)]
    parts = ['fixed']
    for i, block in enumerate(chunks[1:]):
        name = f"piece{i}"
        parts.append(name)
        result += f"def {name} : Program := ⸨prog|\n" + "\n".join(block) + "\n⸩\n\n"
    result += "def code : Program := " + " ++ ".join(parts[1:]) + "\n\n"
    sizes = [0 if l.endswith(':') else 4 for l in (prefix+body).splitlines()]
    if x:
        sizes = ast.literal_eval(re.search(r'def widths : List Nat := (\[.*\])',rest)[1])
    blob = ast.literal_eval(re.search(r'def bytes : List UInt8 := (\[.*\])',rest)[1])
    rest = re.sub(r'def (widths|bytes) : List (Nat|UInt8) := (\[.*\])','',rest)
    rest = rest.split("-- The entire linked")[0]
    width = '(max 1)' if x else '(fun _ => 4)'
    address = 0
    cursor = 0
    boundaries = [0]
    labels = []
    for i, block in enumerate(chunks):
        ws = sizes[cursor:cursor + len(block)]
        cursor += len(block)
        begin = address
        for line, w in zip(block,ws,strict=True):
            if line.endswith(':'):
                labels.append((line.strip()[:-1],address if x else address//4))
            address += w
        boundaries.append(address if x else address//4)
        result += f"def widths{i} : List Nat := {ws}\n"
        result += f"def bytes{i} : List UInt8 := {blob[begin:address]}\n"
    if cursor != len(sizes) or address != len(blob):
        raise ValueError("Invalid image boundaries")
    for name, typ in [('widths','Nat'),('bytes','UInt8')]:
        result += f"def {name} : List {typ} := " + ' ++ '.join(f'{name}{i}' for i in range(len(parts))) + '\n'
    # A collision is a failed proof. The numbering is used only for the
    # finite label uniqueness check, never to resolve a target.
    raw = [number(l) for l,_ in labels]
    modulus = next(m for m in range(3000,65536) if len({k%m for k in raw})==len(labels))
    codes = [k % modulus for k in raw]
    result += rest.replace('@[instance_reducible]', f"""
def labels : List Nat := {codes}

theorem unique : (Kraken.Program.labels (prog code)).Nodup :=
  RaftImage.distinct _ {modulus} labels (by decide +kernel) (by decide +kernel)

theorem sizes : RaftImage.Checked {width} (prog code) widths = true := by decide +kernel

@[instance_reducible]""")
    result = result.replace('unique_labels := by decide +kernel', 'unique_labels := unique')
    result = result.replace('no_overflow := by decide +kernel',
        f'no_overflow := RaftImage.fits _ _ widths {width} (fun _ => rfl) sizes (by decide +kernel)')
    addresses = "[" + ", ".join(f'({json.dumps(l)}, {pc})' for l,pc in labels) + "]"
    ws = "widths " if x else ""
    result += f"""
theorem measured : (prog code).mapIdx (fun i _ => layout.size i) = widths :=
  RaftImage.measured _ _ widths {width} (fun _ => rfl) sizes

def addresses : List (String × Nat) := {addresses}

theorem positions : RaftImage.{arch}.offsets (prog code) {ws}0 = addresses := by decide +kernel

end LaceImage
"""
    cert = f"""module

public import RaftProgram

@[expose] public section
namespace LaceImage
open GenericLace.Native.{arch}
open RaftImage.{arch}

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

"""
    for i, part in enumerate(parts):
        check = ', '.join(['by decide +kernel'] * (3 if x else 2))
        widths = f"widths{i} " if x else ""
        cert += f"""theorem part{i} : Segment addresses {part} {widths}{boundaries[i]} {boundaries[i+1]} bytes{i} :=
  ⟨{check}⟩

"""
    combined = f"part{len(parts)-1}"
    for i in reversed(range(len(parts)-1)):
        combined = f'part{i}.append ({combined})'
    args = 'widths (fun _ => rfl) sizes' if x else 'unique'
    cert += f"""theorem allParts : Segment addresses (prog code) {ws}0 {boundaries[-1]} bytes :=
  {combined}

theorem encoded : letI := layout; encoding (prog code) = some bytes := by
  letI := layout
  rw [RaftImage.{arch}.encoded (prog code) {args}, positions]
  exact allParts.output

end LaceImage
"""
    return result, cert


def embeddings(template, prefix, arch, routines, symbols):
    x = arch == "X64"
    body = template.split('def code : Program := ⸨prog|\n')[1].split('⸩')[0]
    lines = (prefix+body).splitlines()
    sizes = [0 if l.endswith(':') else 4 for l in lines]
    if x:
        sizes = ast.literal_eval(re.search(r'def widths : List Nat := (\[.*\])',template)[1])
    imports = ''.join(f'public import {mod}\n' for mod in symbols.values())
    result = f'''module
public import ImageSuffix
{imports}
@[expose] public section
open GenericLace.Native.{arch} GenericLace.Native.Snapshots.{arch}
open RaftImage.{arch}

set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
attribute [local instance] LaceImage.layout
local notation "big" => prog LaceImage.code

namespace RaftSymbols
'''
    first = lines.index(routines[0][1]+':')
    steps = []
    position = sum(sizes[:first])
    for i, (alias,name,code) in enumerate(routines):
        idx = lines.index(name+':')
        count = len(code.splitlines())
        ws = sizes[idx:idx+count]
        if position != sum(sizes[:idx]):
            raise ValueError(f'Bad start for {name}')
        mod = symbols[name]
        data = mod+'.widths' if x else str(ws)
        result += f'''def widths{i} : List Nat := {data}
theorem closed{i} : Closed {mod}.code := by unfold Closed; decide +kernel
'''
        steps.append((i,mod,alias,name,position))
        position += sum(ws)
    for i,mod,alias,name,position in reversed(steps):
        if i+1 == len(steps):
            result += f'''def tail{i} : Program := []
def rest{i} : List Nat := []
theorem suffixClosed{i} : Closed ({mod}.code ++ tail{i}) := by simpa [tail{i}] using closed{i}
'''
        else:
            j,other,call,_,_ = steps[i+1]
            result += f'''def tail{i} : Program := .label "{call}" :: ({other}.code ++ tail{j})
def rest{i} : List Nat := 0 :: (widths{j} ++ rest{j})
theorem suffixClosed{i} : Closed ({mod}.code ++ tail{i}) :=
  Closed.append closed{i} (Closed.alias _ suffixClosed{j})
'''
    for i,mod,alias,name,position in steps:
        result += f'''theorem at{i} : Suffix {position} ({mod}.code ++ tail{i}) (widths{i} ++ rest{i}) :=
'''
        if i == 0:
            result += f'''  initial (start := {first}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
'''
        else:
            prev = steps[i-1][1]
            result += f'''  Suffix.next (fn := {prev}.code) (us := widths{i-1}) (alias := "{alias}")
    at{i-1} (by decide +kernel) (by decide +kernel)
'''
    result += 'end RaftSymbols\n\nopen RaftSymbols\n'
    for i,mod,alias,name,position in steps:
        result += f'''
attribute [local instance] {mod}.layout in
theorem {mod}.embedded : Embedded {mod}.code big "{name}" :=
  Suffix.embedded _ at{i} (by decide +kernel) closed{i} suffixClosed{i} (by decide +kernel) (fun _ => rfl)
'''
    return result
