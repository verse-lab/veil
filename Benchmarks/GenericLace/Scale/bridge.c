#include <lean/lean.h>
#include <stdint.h>
extern void *calloc(size_t, size_t);
extern void free(void *);
typedef struct { uint64_t code, bad; } Result;
Result lace(uint64_t fuel, uint64_t *queue, uint64_t *markers, const uint64_t *roots, uint64_t count);

lean_obj_res scale_call(uint64_t fuel, b_lean_obj_arg input) {
    const size_t n = 100000000;
    size_t count = lean_array_size(input);
    if (count >= (1u << 24))
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("too many roots")));
    uint64_t *queue = calloc(n + 2 * count, sizeof(uint64_t));
    if (!queue)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("queue allocation failed")));
    uint64_t *roots = queue + count + n;
    for (size_t i = 0; i < count; ++i) {
        uint64_t k = lean_unbox_uint64(lean_array_get_core(input, i));
        if (k < 8 || k > n * 8 || k % 8 != 0) {
            free(queue);
            return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("invalid root")));
        }
        roots[i] = k;
    }
    // First two words store the result. Keys are nonzero and measured in bytes.
    size_t size = (n + 2) * sizeof(uint64_t);
    lean_obj_res bytes = lean_alloc_sarray(1, size, size);
    uint64_t *p = (uint64_t *)lean_sarray_cptr(bytes);
    __builtin_memset(p, 0, size);
    Result r = lace(fuel, queue + count, p + 1, roots, count);
    free(queue);
    p[0] = r.code;
    p[1] = r.bad;
    return lean_io_result_mk_ok(bytes);
}

uint64_t scale_word(b_lean_obj_arg bytes, size_t i) {
    if (i >= lean_sarray_size(bytes)/8) return 0;
    uint64_t x;
    __builtin_memcpy(&x, lean_sarray_cptr(bytes) + 8*i, 8);
    return x;
}
