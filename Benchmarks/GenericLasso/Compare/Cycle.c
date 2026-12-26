/* Use the CLI's actual predecessor decoder and the warm benchmark's
 * sparse reset. The queue and marker table start empty for every call. */
#define main rotor_cli_main
#include "../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Runner.c"
#undef main
#include <lean/lean.h>
#include "../Packed/Reuse.h"
#include "Inputs.h"

static uint64_t *marks, *boundary, *trace;

static void allocate_workspace(void) {
    size_t words = (size_t)SLOTS * 3 + ROOTS + 3;
    marks = mmap(NULL, words * sizeof(*marks), PROT_READ | PROT_WRITE,
                 MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
    if (marks == MAP_FAILED)
        fail("mmap failed");
    boundary = marks + SLOTS + 2 + ROOTS;
    trace = boundary + SLOTS + 1;
}

static size_t check_property(const uint64_t *roots, int failing) {
    Result r = lace(UINT64_MAX, boundary, marks, roots, ROOTS);
    size_t n = 0;
    if (!failing) {
        if (r.code != EXPLORED + 2 || r.bad)
            fail("high count or verdict mismatch");
    } else {
        if (r.code != 1)
            fail("readyHigh should fail");
        n = retrace(r.bad, (uint64_t)SLOTS * 8, marks, roots, ROOTS, trace);
        if (n != sizeof(path) / sizeof(*path))
            fail("wrong path length");
        for (size_t j = 0; j < n; ++j)
            if (trace[n - 1 - j] != path[j])
                fail("wrong cycle path");
    }
    clear_used(boundary, marks);
    return n;
}

lean_obj_res rotor_cycle_path(void) {
    if (!marks)
        allocate_workspace();
    check_property(high, 0);
    size_t n = check_property(ready_high, 1);
    /* retrace stores the bad key first. Cons each key onto a fresh list
       to give the Lean witness decoder a path starting at the root. */
    lean_object *xs = lean_box(0);
    for (size_t j = 0; j < n; ++j) {
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_uint64_to_nat(trace[j]));
        lean_ctor_set(cell, 1, xs);
        xs = cell;
    }
    return lean_io_result_mk_ok(xs);
}
