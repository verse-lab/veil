/* The model closure executes synchronously on the checker thread. Neither
   the machine code nor a callback retains a pointer into Lean's heap. */
#include <lean/lean.h>

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Lasso packed rows require a little-endian host"
#endif

typedef struct {
    lean_object *invoke, *error;
    Word *data;
    size_t capacity;
} VeilLassoModel;

static lean_obj_res veil_lasso_error(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res veil_lasso_words(const Word *xs, size_t n) {
    lean_object *arr = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; ++i)
        lean_array_set_core(arr, i, lean_box_uint64(xs[i]));
    return arr;
}

static int veil_lasso_query(void *ctx, const Word *request, size_t n, const Word **data, size_t *len) {
    VeilLassoModel *model = ctx;
    if (model->error) return 0;
    /* One packed buffer, including for masks with their high bit set. */
    if (n > (SIZE_MAX - sizeof(lean_sarray_object)) / sizeof(Word)) {
        model->error = veil_lasso_error("Lasso assembly sent an oversized request");
        return 0;
    }
    size_t size = n * sizeof(Word);
    lean_object *query = lean_alloc_sarray(1, size, size);
    if (size) memcpy(lean_sarray_cptr(query), request, size);
    lean_inc(model->invoke);
    lean_object *r = lean_apply_2(model->invoke, query, lean_io_mk_world());
    if (lean_io_result_is_error(r)) {
        model->error = r;
        return 0;
    }
    lean_object *arr = lean_io_result_take_value(r);
    size_t bytes = lean_sarray_size(arr);
    if (bytes % sizeof(Word)) {
        lean_dec(arr);
        model->error = veil_lasso_error("Lasso assembly received an incomplete model word");
        return 0;
    }
    size_t count = bytes / sizeof(Word);
    if (count > model->capacity) {
        Word *buf = count <= SIZE_MAX / sizeof(Word) ? realloc(model->data, count * sizeof(Word)) : NULL;
        if (!buf) {
            lean_dec(arr);
            model->error = veil_lasso_error("Lasso assembly could not allocate a model response");
            return 0;
        }
        model->data = buf;
        model->capacity = count;
    }
    if (bytes) memcpy(model->data, lean_sarray_cptr(arr), bytes);
    lean_dec(arr);
    *data = model->data;
    *len = count;
    return 1;
}

static lean_obj_res veil_lasso_result(const VeilJob *job) {
    if (!job->found) return lean_io_result_mk_ok(veil_lasso_words((Word[]){0, job->count}, 2));
    if (job->mode == 1) return lean_io_result_mk_ok(veil_lasso_words((Word[]){1}, 1));
    size_t width = job->products ? 2 : 1;
    size_t limit = (PTRDIFF_MAX / sizeof(Word) - 2) / width;
    if (!job->stemLen || job->loopLen < 2 || !job->stem || !job->loop ||
        job->stem[job->stemLen - 1] != job->loop[0] ||
        job->loopLen > limit || job->stemLen > limit - job->loopLen)
        return veil_lasso_error("Lasso assembly returned an invalid witness");
    size_t length = job->stemLen + job->loopLen;
    size_t n = 2 + width * length;
    lean_object *arr = lean_alloc_array(n, n);
    lean_array_set_core(arr, 0, lean_box_uint64(1));
    lean_array_set_core(arr, 1, lean_box_uint64(job->stemLen));
    size_t pos = 2;
    for (size_t i = 0; i < length; ++i) {
        Word id = i < job->stemLen ? job->stem[i] : job->loop[i - job->stemLen];
        if (job->products) {
            const VeilPairCell *v = veil_pair_by_id(job->products, id);
            if (!v) {
                lean_array_set_size(arr, pos);
                lean_dec(arr);
                return veil_lasso_error("Lasso assembly returned an unknown product vertex");
            }
            lean_array_set_core(arr, pos++, lean_box_uint64(veil_pair_system(job->products, v)));
            lean_array_set_core(arr, pos++, lean_box_uint64(v->property));
        } else {
            lean_array_set_core(arr, pos++, lean_box_uint64(id));
        }
    }
    return lean_io_result_mk_ok(arr);
}

static lean_obj_res veil_lasso_call(Word *args, size_t n, lean_object *invoke) {
    if (n == 6 && args[0] == 3) {
        LassoBranch b = lasso_branches(args[1], args[2], args[3], args[4], args[5]);
        return lean_io_result_mk_ok(veil_lasso_words((Word[]){b.code, b.total}, 2));
    }
    /* Tag 4 selects pair keys for the existing Streett search (mode 0). */
    int paired = n && args[0] == 4;
    size_t rootWidth = paired ? 3 : 2;
    if (n < 7 || (!paired && args[0] > 2) || args[1] >= 64 || args[3] > 64 ||
        args[6] > n - 7 || (n - 7 - args[6]) % rootWidth ||
        args[6] < 2 * args[3] || args[6] - 2 * args[3] != args[4] ||
        ((paired || args[0] == 0) && args[2] != ((Word)1 << args[1])))
        return veil_lasso_error("Lasso assembly received an invalid search descriptor");
    VeilLassoModel model = { .invoke = invoke };
    VeilProducts products = {0};
    VeilJob job = {
        .products = paired ? &products : NULL,
        .mode = paired ? 0 : args[0], .markCount = args[1], .cycleMask = args[2],
        .optionCount = args[3], .groupCount = args[4], .allOptions = args[5],
        .specWords = args[6], .spec = args + 7, .roots = args + 7 + args[6],
        .numRoots = (n - 7 - args[6]) / rootWidth, .ctx = &model, .query = veil_lasso_query
    };
    const char *error = veil_run_search(&job);
    if (!error && job.found && job.mode != 1)
        error = paired ? veil_pair_witness(&job) : veil_witness(&job);
    lean_obj_res result = model.error ? model.error :
        error ? veil_lasso_error(error) : veil_lasso_result(&job);
    veil_free_search(&job);
    free(model.data);
    return result;
}

lean_obj_res veil_lasso_interned(lean_obj_arg config, lean_obj_arg invoke) {
    size_t n = lean_array_size(config);
    Word *args = n && n <= SIZE_MAX / sizeof(Word) ? malloc(n * sizeof(Word)) : NULL;
    lean_obj_res result;
    if (!args) result = veil_lasso_error("Lasso assembly could not read the search descriptor");
    else {
        for (size_t i = 0; i < n; ++i)
            args[i] = lean_unbox_uint64(lean_array_get_core(config, i));
        result = veil_lasso_call(args, n, invoke);
    }
    free(args);
    lean_dec(config);
    lean_dec(invoke);
    return result;
}
