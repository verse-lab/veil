"""Link the verified kernels with the Lace FIFO and snapshot controller."""
from pathlib import Path
import subprocess
import sys
import fused

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(fused.library.GENERIC / 'Snapshots'))
import dispatch
import image


def program(arch):
    model = image._actions(HERE / arch / 'model.s',arch)
    routines = [
        dispatch.interner(arch),
        ('expand_entry','paxos_expand',fused.code(arch)),
        *((name+'_entry','paxos_'+name,image._actions(HERE / arch / (name+'.s'),arch))
          for name in ['maps','insert','consistent'])
    ]
    return model,routines


def build(arch,out,cross):
    model,routines = program(arch)
    asm,exe = out / 'paxos.s',out / 'paxos'
    asm.write_text(dispatch.program(arch,model,routines))
    flags = ['-O2','-Wall','-Wextra','-Werror','-fuse-ld=lld','-I',dispatch.HERE]
    if cross:
        flags.extend(['--target=aarch64-linux-gnu', f'--sysroot={cross}',
                      f"--gcc-toolchain={cross / 'usr'}", '-static'])
    subprocess.run(['clang', *flags, asm, HERE / 'Run.c', '-o',exe],check=True)
    provider = dispatch.provider(arch,model,routines)
    image.bind(arch,exe,out,'lace',dispatch.prefix(arch)+provider,asm,fifo_actions=provider)
    return exe


def reference(paths):
    import os
    result = subprocess.run(['lean', HERE / 'Reference.lean'],check=True,text=True,
                            env={**os.environ,'LEAN_PATH':paths},stdout=subprocess.PIPE)
    counts = [int(x) for x in result.stdout.splitlines() if x.isdigit()]
    if len(counts)!=4 or min(counts)<=0:
        raise ValueError(f'Unexpected reference counts: {result.stdout}')
    return counts


def verify(arch,root,paths,cross,qemu,counts):
    import os
    import re
    out = root / (arch+'Full')
    out.mkdir()
    exe = build(arch,out,cross)
    cmd = [*([qemu] if cross else []),exe]
    for params,expected in zip([(1,1,0),(2,2,0),(3,2,0),(3,2,1)],counts,strict=True):
        report = subprocess.check_output([*cmd,*map(str,params),'10000','8'],text=True)
        print(report,end='',flush=True)
        found = re.search(r': (\d+) states,',report)
        if not found or int(found[1])!=expected:
            raise ValueError(f'{params} should reach {expected} states')
    # Both the interner and the storage cursor can exhaust independently.
    for cap,mib in [(1,8),(10000,1)]:
        run = subprocess.run([*cmd,'3','2','1',str(cap),str(mib)],text=True,capture_output=True)
        if run.returncode!=2 or 'exhausted' not in run.stderr:
            raise ValueError(f'failed to report exhaustion with capacity {cap}, arena {mib} MiB')
    local = os.pathsep.join([str(out),str(root),paths])
    fused.library.compile_module(out / 'LaceImage.lean',out,local,quiet=True)
    return exe


def prepare(root,path):
    for name in ('Intern','InternTable'):
        fused.library.compile_module(dispatch.HERE / f'{name}.lean',root,path,quiet=True)
    for name in ('Payload','SnapshotEquality','Instance','RuntimeFilter','TypeOKMonitor','Finite'):
        fused.library.compile_module(HERE / f'{name}.lean',root,path,quiet=True)


def prove(arch,root,paths,exe):
    import os
    out = root / (arch+'Full')
    snapshots = root / (arch+'Snapshots')
    snapshots.mkdir()
    dispatch.intern.verify(arch,root,paths,exe,snapshots)
    local = os.pathsep.join([str(out),str(root),str(snapshots),
                             str(root/(arch+'Expand')),str(root/(arch+'State')),paths])
    model,routines = program(arch)
    symbols = {name:name.split('_')[1].capitalize()+'Image' for _,name,_ in routines}
    dispatch.prove_embeddings(arch,model,routines,symbols,out,local)
    dispatch.prove_wrapper(arch,out,local)
    prove_execution(arch,out,local)


def prove_execution(arch,out,local):
    dispatch.prove_storage(arch,out,local)
    fused.library.compile_module(dispatch.HERE.parent / 'FifoComplete.lean',out,local,quiet=True)
    fused.library.compile_module(dispatch.HERE / 'Discovery.lean',out,local,quiet=True)
    for module in ['Execution','Control','ControlABI','ControlCheck','ControlCache',
                   'ControlApply','ControlFinish','ControlMemory','ControlDeliver',
                   'ControlHeader','ControlExpand','ControlRefresh','ControlChoose',
                   'ControlResponse','ControlEffects','ControlInterface','ControlDispatch',
                   'ControlLink','ControlBuffers','ControlSequence','ControlLayout','ControlInitial',
                   'Safety','LinkedPaxos','LassoExecution']:
        source = out / (module+'.lean')
        source.write_text(fused.render(arch,module))
        fused.library.compile_module(source,out,local,quiet=module not in (
            'Execution','ControlEffects','ControlLink','ControlSequence','LinkedPaxos','LassoExecution'))
