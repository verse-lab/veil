/* The model closure executes synchronously on the checker thread. Neither
   the machine code nor a callback retains a pointer into Lean's heap. */
#include <lean/lean.h>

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
    lean_inc(model->invoke);
    lean_object *r = lean_apply_2(model->invoke, veil_lasso_words(request, n), lean_io_mk_world());
    if (lean_io_result_is_error(r)) {
        model->error = r;
        return 0;
    }
    lean_object *arr = lean_io_result_take_value(r);
    size_t count = lean_array_size(arr);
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
    for (size_t i = 0; i < count; ++i)
        model->data[i] = lean_unbox_uint64(lean_array_get_core(arr, i));
    lean_dec(arr);
    *data = model->data;
    *len = count;
    return 1;
}

static lean_obj_res veil_lasso_result(const VeilJob *job) {
    if (!job->found) return lean_io_result_mk_ok(veil_lasso_words((Word[]){0, job->count}, 2));
    if (job->mode == 1) return lean_io_result_mk_ok(veil_lasso_words((Word[]){1}, 1));
    if (!job->stemLen || job->loopLen < 2 || !job->stem || !job->loop ||
        job->stem[job->stemLen - 1] != job->loop[0] ||
        job->loopLen > SIZE_MAX / sizeof(Word) - 2 ||
        job->stemLen > SIZE_MAX / sizeof(Word) - 2 - job->loopLen)
        return veil_lasso_error("Lasso assembly returned an invalid witness");
    size_t n = 2 + job->stemLen + job->loopLen;
    lean_object *arr = lean_alloc_array(n, n);
    lean_array_set_core(arr, 0, lean_box_uint64(1));
    lean_array_set_core(arr, 1, lean_box_uint64(job->stemLen));
    for (size_t i = 0; i < job->stemLen; ++i)
        lean_array_set_core(arr, 2 + i, lean_box_uint64(job->stem[i]));
    for (size_t i = 0; i < job->loopLen; ++i)
        lean_array_set_core(arr, 2 + job->stemLen + i, lean_box_uint64(job->loop[i]));
    return lean_io_result_mk_ok(arr);
}

static lean_obj_res veil_lasso_call(Word *args, size_t n, lean_object *invoke) {
    if (n == 6 && args[0] == 3) {
        LassoBranch b = lasso_branches(args[1], args[2], args[3], args[4], args[5]);
        return lean_io_result_mk_ok(veil_lasso_words((Word[]){b.code, b.total}, 2));
    }
    if (n < 7 || args[0] > 2 || args[1] >= 64 || args[3] > 64 ||
        args[6] > n - 7 || (n - 7 - args[6]) % 2 ||
        args[6] < 2 * args[3] || args[6] - 2 * args[3] != args[4] ||
        (args[0] == 0 && args[2] != ((Word)1 << args[1])))
        return veil_lasso_error("Lasso assembly received an invalid search descriptor");
    VeilLassoModel model = { .invoke = invoke };
    VeilJob job = {
        .mode = args[0], .markCount = args[1], .cycleMask = args[2],
        .optionCount = args[3], .groupCount = args[4], .allOptions = args[5],
        .specWords = args[6], .spec = args + 7, .roots = args + 7 + args[6],
        .numRoots = (n - 7 - args[6]) / 2, .ctx = &model, .query = veil_lasso_query
    };
    const char *error = veil_run_search(&job);
    if (!error && job.found && job.mode != 1) error = veil_witness(&job);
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
