#include <lean/lean.h>
#include <stdint.h>

/* The handler owns its argument. Only the closure and the current search
   state cross the boundary. No pointers to interned Lean data enter the
   assembly algorithm. */
typedef struct {
    lean_object *handler;
    lean_object *state;
} Context;

extern uint64_t lasso_dfs(Context *, uint64_t);

__attribute__((visibility("hidden")))
uint64_t veil_lasso_handler(Context *ctx, uint64_t request) {
    lean_inc(ctx->handler);
    lean_object *pair = lean_apply_2(ctx->handler, ctx->state, lean_box_uint64(request));
    ctx->state = lean_ctor_get(pair, 0);
    lean_inc(ctx->state);
    uint64_t reply = lean_unbox_uint64(lean_ctor_get(pair, 1));
    lean_dec(pair);
    return reply;
}

LEAN_EXPORT lean_object *veil_lasso_dfs(lean_object *handler, lean_object *state, uint64_t request) {
    Context ctx = { handler, state };
    uint64_t found = lasso_dfs(&ctx, request);
    lean_dec(ctx.handler);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, ctx.state);
    lean_ctor_set(pair, 1, lean_box_uint64(found));
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, pair);
    return some;
}
