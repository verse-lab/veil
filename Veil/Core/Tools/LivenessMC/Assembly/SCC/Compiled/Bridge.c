// Native entry point for Veil.LivenessMC.Assembly.Bridge. The checker and
// the recovery routine call the same pure row function through Callback.s.
#include <lean/lean.h>
#ifndef LASSO_SCC_RECOVER_H
#include "../Recover.h"
#endif

extern LassoAnswer lasso_scc(LassoNode *, uint64_t, uint64_t);

typedef struct {
    lean_object *expand;
    lean_object *row;
    lean_object *error;
    uint64_t source;
} VeilLassoRows;

// Callback.s has a two-word ABI. Scope the context to one synchronous call
// on this thread, saving the previous binding in case a checker is nested.
static _Thread_local VeilLassoRows *veil_lasso_current;

static lean_object *veil_lasso_error(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

// Keep only the most recent row. Returning from a child can regenerate
// the parent's row, whose indices and interned targets are stable.
uint64_t veil_lasso_edge(uint64_t source, uint64_t cursor) {
    VeilLassoRows *ctx = veil_lasso_current;
    if (ctx->error) return 0;
    if (ctx->source != source) {
        if (ctx->row) lean_dec(ctx->row);
        ctx->row = NULL;
        lean_inc(ctx->expand);
        lean_object *result = lean_apply_2(ctx->expand, lean_box_uint64(source), lean_io_mk_world());
        if (lean_io_result_is_error(result)) {
            ctx->error = result;
            return 0;
        }
        ctx->row = lean_io_result_take_value(result);
        ctx->source = source;
    }
    if (cursor >= lean_array_size(ctx->row)) return 0;
    uint64_t e = lean_unbox_uint64(lean_array_get_core(ctx->row, (size_t)cursor));
    if (!(e & LASSO_KEY) || (e & ~(uint64_t)(LASSO_KEY | LASSO_MISSING))) {
        ctx->error = veil_lasso_error("Lasso assembly received an invalid packed edge");
        return 0;
    }
    return e;
}

static lean_object *veil_lasso_keys(const uint64_t *keys, size_t count) {
    lean_object *arr = lean_alloc_array(count, count);
    for (size_t i = 0; i < count; ++i)
        lean_array_set_core(arr, i, lean_box_uint64(keys[i]));
    return arr;
}

// The assembly loop retains its base pointer across callbacks. A zeroed,
// lazily backed arena keeps that address stable as new IDs are interned.
// Every key is checked before it can reach the loop.
lean_obj_res veil_lasso_search(lean_obj_arg roots, lean_obj_arg expand) {
    const size_t capacity = (LASSO_KEY >> 3) + 1;
    VeilLassoRows ctx = {.expand = expand};
    VeilLassoRows *outer = veil_lasso_current;
    veil_lasso_current = &ctx;
    LassoNode *nodes = calloc(capacity, sizeof(LassoNode));
    if (!nodes) ctx.error = veil_lasso_error("Lasso assembly could not reserve the 24-bit vertex arena");
    LassoWitness walk = {0};
    uint64_t serial = 1;
    for (size_t i = 0; !ctx.error && i < lean_array_size(roots); ++i) {
        uint64_t root = lean_unbox_uint64(lean_array_get_core(roots, i));
        if (!lasso_valid_key(root, capacity)) {
            ctx.error = veil_lasso_error("Lasso assembly received an invalid root");
            break;
        }
        LassoAnswer answer = lasso_scc(nodes, root, serial);
        if (ctx.error) break;
        if (answer.anchor) {
            if (!lasso_recover(nodes, capacity, root, answer, veil_lasso_edge, &walk) && !ctx.error)
                ctx.error = veil_lasso_error("Lasso assembly could not recover the accepting cycle");
            break;
        }
        serial = answer.top;
    }
    veil_lasso_current = outer;
    if (ctx.row) lean_dec(ctx.row);
    lean_dec(expand);
    lean_dec(roots);
    free(nodes);
    if (ctx.error) {
        free(walk.vertices);
        return ctx.error;
    }
    // Return the stem and a closed path, each ending at the anchor.
    // Lean checks closure before putting the extra anchor at the front.
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, veil_lasso_keys(walk.vertices, walk.length ? walk.loop_start + 1 : 0));
    lean_ctor_set(pair, 1, veil_lasso_keys(walk.vertices ? walk.vertices + walk.loop_start : NULL,
                                          walk.length - walk.loop_start));
    free(walk.vertices);
    return lean_io_result_mk_ok(pair);
}
