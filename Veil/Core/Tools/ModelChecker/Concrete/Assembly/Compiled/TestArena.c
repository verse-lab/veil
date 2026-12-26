/* Included after Bridge.c by test.py. Probe the end of the sparse mapping
   directly, without enumerating all the states in between. */
lean_obj_res veil_lace_test_arena(void) {
    VeilLaceContext ctx = { .roots = 3 };
    if (!veil_lace_reserve(&ctx)) return veil_lace_error("Arena reservation failed");
    const size_t last = ctx.capacity;
    volatile uint64_t *marks = ctx.marks;
    volatile uint64_t *queue = ctx.queue + ctx.roots;
    volatile uint64_t *initial = ctx.initial;
    bool ok = marks[0] == (uintptr_t)&ctx && marks[last] == 0 && queue[last - 1] == 0;
    ctx.distinct = last - 1;
    uint64_t key = veil_lace_key(&ctx, lean_box(last));
    ok = ok && key == 8 * last && !ctx.error;
    marks[last] = 17;
    queue[-1] = 23;
    queue[last - 1] = 29;
    initial[0] = 31;
    ok = ok && marks[last] == 17 && queue[-1] == 23 && queue[last - 1] == 29;
    ok = ok && veil_lace_key(&ctx, lean_box(last + 1)) == 1 && ctx.error;
    ok = ok && ctx.distinct == last && marks == ctx.marks && initial == ctx.initial &&
         queue == ctx.queue + ctx.roots && initial[0] == 31;
    if (ctx.error) lean_dec(ctx.error);
    munmap(ctx.marks, ctx.bytes);
    return lean_io_result_mk_ok(lean_box(ok ? last : 0));
}
