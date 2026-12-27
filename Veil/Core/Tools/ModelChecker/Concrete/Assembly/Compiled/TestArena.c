/* Included after Bridge.c by test.py. Probe the end of the sparse mapping
   directly, without enumerating all the states in between. */
lean_obj_res veil_lace_test_arena(lean_obj_arg expand) {
    VeilLaceContext ctx = { .expand = expand, .roots = 1 };
    if (!veil_lace_reserve(&ctx)) {
        lean_dec(expand);
        return veil_lace_error("Arena reservation failed");
    }
    const size_t last = ctx.capacity;
    volatile uint64_t *marks = ctx.marks;
    volatile uint64_t *queue = ctx.queue + ctx.roots;
    volatile uint64_t *initial = ctx.initial;
    bool ok = marks[0] == (uintptr_t)&ctx && marks[last] == 0 && queue[last - 1] == 0;
    if (ok && last >= 2) {
        /* Expand just the penultimate state. The second item in the
           returned row is the largest ID and must take the fast path. */
        ctx.distinct = last - 1;
        initial[0] = 8 * (last - 1);
        queue[last - 1] = 29;
        VeilLaceResult result = veil_lace_fifo(1, ctx.queue + ctx.roots, ctx.marks, ctx.initial, 1);
        ok = result.code == 0 && !ctx.error && ctx.distinct == last &&
             marks[last] == (initial[0] << 24) + 1 && queue[0] == 8 * last &&
             queue[-1] == initial[0] && queue[last - 1] == 29;
    } else {
        ok = false;
    }
    ok = ok && veil_lace_key(&ctx, lean_box(last + 1)) == 1 && ctx.error;
    ok = ok && ctx.distinct == last && marks == ctx.marks && initial == ctx.initial &&
         queue == ctx.queue + ctx.roots && initial[0] == 8 * (last - 1);
    lean_dec(expand);
    if (ctx.row) lean_dec(ctx.row);
    if (ctx.error) lean_dec(ctx.error);
    munmap(ctx.marks, ctx.bytes);
    return lean_io_result_mk_ok(lean_box(ok ? last : 0));
}
