"""Share the two identical post-dispatch paths with the Streett controller."""
from pathlib import Path


def edge_proof(arch):
    src = Path(__file__).parent.parent / "Dispatch" / arch / "Caller.lean.in"
    text = src.read_text()
    proof = text[text.index("theorem linked_route_edge"):text.index("#print axioms linked_route_edge")]
    return proof.replace("pass_dispatch+17", "cross_dispatch+13").replace(
        "pass_push", "cross_push").replace("pass_update", "cross_update")
