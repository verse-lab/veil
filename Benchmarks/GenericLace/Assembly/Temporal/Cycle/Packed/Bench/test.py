"""x86-64 runtime regressions and optional scaling experiments with synthetic graphs."""

import argparse
import json
from pathlib import Path
import platform
import subprocess
import tempfile

import run


def fixture(work, actions):
    """Use the same assembled FIFO and monitor with a runtime-only edge function."""
    source = work / "Actions.s"
    source.write_text((run.PACKED / "X64/Monitor.s").read_text() + "\n" + actions)
    run.image.build("X64", source, work)
    subprocess.run(["clang", "-fuse-ld=lld", "-no-pie", "-std=c11", "-O2",
                    run.CYCLE / "Runner.c", work / "lace.s", "-o", work / "runner"], check=True)
    return run.link(work, "X64")


def regression(work):
    exe, _ = fixture(work, (run.HERE / "Marked.s").read_text())
    bound = 2**29 - 8

    def search(roots, maximum=bound):
        return run.measure(exe, "fixture", maximum, roots, 3, 500, None)

    full = search([8, 16, 24], 24)
    assert full["code"] == 5 and full["discoveries"] == 3
    assert search([8, 8, 16, 24, 16], 24)["code"] == full["code"]
    assert search([], 0)["code"] == 2
    assert search([4104])["code"] == 4  # unmarked self-loop never accepts
    positive = search([32760, 32760])
    assert positive["code"] == 1 and positive["bad"] == 2**27 - 8
    assert positive["discoveries"] == 9  # includes queued work after early termination
    cli = json.loads(subprocess.check_output([work / "runner", "marked", str(bound), "32760"]))
    assert cli["path"] == [32760, (32760 << 12) | 8184 | (2 << 27), 2**27 - 8]

    # Replacing a single edge word in the assembly must break the byte check.
    source = work / "lace.s"
    source.write_text(source.read_text().replace("$268443640", "$268443648"))
    try:
        run.link(work, "X64")
    except ValueError as exc:
        assert "differs from the original runner" in str(exc)
    else:
        raise AssertionError("changed assembly accepted")
    print("Arena reuse, branching, acceptance marks and byte checks passed")


def scale(work, vertices, cpu):
    """A chain versus the same chain plus two forward shortcuts per vertex."""
    expected = vertices * (vertices + 1) // 2
    checks = max(1, 2000000 // expected)
    for fanout in [1, 3]:
        # Ascending neighbors up to the first past-the-end edge.
        actions = f"""
  cmpq ${fanout}, %r11
  jz scale_end
  shlq $3, %r11
  addq %r11, %rax
  addq $8, %rax
  cmpq ${8 * (vertices + 1)}, %rax
  jz scale_end
  jmp lasso_resume
scale_end:
  xorq %rax, %rax
  jmp lasso_resume
"""
        exe, binding = fixture(work, actions)
        r = run.measure(exe, "acyclic", 2**27 - 8, [8], 9, checks, cpu)
        assert r["code"] == expected + 2 and r["discoveries"] == expected
        print(f"Unverified synthetic DAG, {vertices} vertices, up to {fanout} edges, "
              f"{expected} discoveries, {r['median_ns'] / 1e6:.3f} ms/search, "
              f"{r['median_ns'] / expected:.2f} ns/discovery "
              f"({binding['engine_bytes']} shared bytes)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, help="also time two DAGs with this many vertices")
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    if args.scale is not None and not 1 <= args.scale <= 4095:
        parser.error("--scale expects 1 to 4095 vertices")
    if platform.machine() != "x86_64":
        parser.error("these assembly fixtures require x86-64")
    with tempfile.TemporaryDirectory() as tmp:
        regression(Path(tmp))
        if args.scale:
            scale(Path(tmp), args.scale, args.cpu)


if __name__ == "__main__":
    main()
