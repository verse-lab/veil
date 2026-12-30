/* Included only in a compiled safety checker. The generic FIFO is copied
   from the Kraken quotations by sync.py. The register adapter, storage
   allocation, Lean ABI and model callback are outside that proof. */
#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>

/* leanc's minimal sysroot omits sys/mman.h. The supported Linux and
   Darwin targets all use 64-bit off_t. */
#if __has_include(<sys/mman.h>)
#include <sys/mman.h>
#else
extern void *mmap(void *, size_t, int, int, int, int64_t);
extern int munmap(void *, size_t);
#endif

#if defined(__APPLE__)
#define VEIL_LACE_SYM(name) "_" #name
#else
#define VEIL_LACE_SYM(name) #name
#endif

/* Index zero calls C to expand the state and validate its row. Later
   indices read the retained Lean array directly through marks[0].
   Lean tags a small Nat n as 2*n+1, so (slot-1)*4 gives the byte key
   8*n expected by the FIFO. An exhausted row returns zero.

   Both adapters spill the live registers in this order. The callback
   leaves the spilled registers and all three buffers unchanged. */
typedef struct {
    uint64_t fuel;
    const uint64_t *head, *marks, *tail;
    uint64_t count, key, index;
} VeilLaceFrame;

typedef struct {
    uint64_t code, bad;
} VeilLaceResult;

extern VeilLaceResult veil_lace_fifo(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t);

/* On ELF, make the verified prefix separately extractable from the
   unverified callback adapter that follows the final label. */
#ifdef __ELF__
#define VEIL_LACE_TYPE ".type veil_lace_fifo,%function\n"
#define VEIL_LACE_SIZE ".size veil_lace_fifo,.-veil_lace_fifo\n"
#else
#define VEIL_LACE_TYPE ""
#define VEIL_LACE_SIZE ""
#endif

#if defined(__x86_64__) && !defined(_WIN32)
__asm__(
    ".text\n.p2align 4\n"
    ".globl " VEIL_LACE_SYM(veil_lace_fifo) "\n"
    VEIL_LACE_TYPE
    VEIL_LACE_SYM(veil_lace_fifo) ":\n"
    /* BEGIN X64 */
    "  movq %rcx, %r9\n"
    "  movq %r8, %r10\n"
    "  movq %rsi, %rcx\n"
    "  movq $2, %r8\n"
    "Lveil_lace_seed:\n"
    "  cmpq $0, %r10\n"
    "  jz Lveil_lace_loop\n"
    "  movq (%r9), %rax\n"
    "  movq (%rdx,%rax), %r11\n"
    "  cmpq $0, %r11\n"
    "  jnz Lveil_lace_advance\n"
    "  movq %r10, (%rdx,%rax)\n"
    "  subq $8, %rsi\n"
    "  movq %rax, (%rsi)\n"
    "  addq $1, %r8\n"
    "Lveil_lace_advance:\n"
    "  addq $8, %r9\n"
    "  subq $1, %r10\n"
    "  jmp Lveil_lace_seed\n"
    "Lveil_lace_loop:\n"
    "  movq $0, %rax\n"
    "  cmpq $0, %rdi\n"
    "  jz Lveil_lace_done\n"
    "  movq %r8, %rax\n"
    "  cmpq %rcx, %rsi\n"
    "  jz Lveil_lace_done\n"
    "  subq $1, %rdi\n"
    "  movq (%rsi), %r9\n"
    "  addq $8, %rsi\n"
    "  movq $0, %r10\n"
    "  jmp Lveil_lace_next\n"
    "Lveil_lace_accept:\n"
    "  cmpq $0, %rax\n"
    "  jz Lveil_lace_loop\n"
    "  cmpq $1, %rax\n"
    "  jz Lveil_lace_fail\n"
    "  movq (%rdx,%rax), %r11\n"
    "  cmpq $0, %r11\n"
    "  jnz Lveil_lace_skip\n"
    "  movq %r9, %r11\n"
    "  shlq $24, %r11\n"
    "  addq %r10, %r11\n"
    "  movq %r11, (%rdx,%rax)\n"
    "  movq %rax, (%rcx)\n"
    "  addq $8, %rcx\n"
    "  addq $1, %r8\n"
    "Lveil_lace_skip:\n"
    "  addq $1, %r10\n"
    "  jmp Lveil_lace_next\n"
    "Lveil_lace_fail:\n"
    "  movq %r9, %rdx\n"
    "  jmp Lveil_lace_return\n"
    "Lveil_lace_done:\n"
    "  xorq %rdx, %rdx\n"
    "Lveil_lace_return:\n"
    "  ret\n"
    "Lveil_lace_next:\n"
    /* END X64 */
    VEIL_LACE_SIZE
    "  testq %r10, %r10\n"
    "  jz Lveil_lace_expand\n"
    "  movq (%rdx), %r11\n"
    "  xorl %eax, %eax\n"
    "  cmpq (%r11), %r10\n"
    "  jae Lveil_lace_accept\n"
    "  movq 8(%r11), %r11\n"
    "  movq (%r11,%r10,8), %rax\n"
    "  leaq -4(,%rax,4), %rax\n"
    "  jmp Lveil_lace_accept\n"
    "Lveil_lace_expand:\n"
    "  pushq %r10\n"
    "  pushq %r9\n"
    "  pushq %r8\n"
    "  pushq %rcx\n"
    "  pushq %rdx\n"
    "  pushq %rsi\n"
    "  pushq %rdi\n"
    "  movq %rsp, %rdi\n"
    "  call " VEIL_LACE_SYM(veil_lace_row) "\n"
    "  popq %rdi\n"
    "  popq %rsi\n"
    "  popq %rdx\n"
    "  popq %rcx\n"
    "  popq %r8\n"
    "  popq %r9\n"
    "  popq %r10\n"
    "  jmp Lveil_lace_accept\n"
);
#elif defined(__aarch64__) && !defined(_WIN32)
__asm__(
    ".text\n.p2align 4\n"
    ".globl " VEIL_LACE_SYM(veil_lace_fifo) "\n"
    VEIL_LACE_TYPE
    VEIL_LACE_SYM(veil_lace_fifo) ":\n"
    /* BEGIN Arm64 */
    "  mov x5, x3\n"
    "  mov x6, x4\n"
    "  mov x3, x1\n"
    "  mov x4, #2\n"
    "Lveil_lace_seed:\n"
    "  cbz x6, Lveil_lace_loop\n"
    "  ldr x7, [x5]\n"
    "  ldr x8, [x2, x7]\n"
    "  cbnz x8, Lveil_lace_advance\n"
    "  str x6, [x2, x7]\n"
    "  sub x1, x1, #8\n"
    "  str x7, [x1]\n"
    "  add x4, x4, #1\n"
    "Lveil_lace_advance:\n"
    "  add x5, x5, #8\n"
    "  sub x6, x6, #1\n"
    "  b Lveil_lace_seed\n"
    "Lveil_lace_loop:\n"
    "  cbz x0, Lveil_lace_done\n"
    "  eor x8, x1, x3\n"
    "  cbz x8, Lveil_lace_empty\n"
    "  sub x0, x0, #1\n"
    "  ldr x5, [x1]\n"
    "  add x1, x1, #8\n"
    "  mov x6, #0\n"
    "  b Lveil_lace_next\n"
    "Lveil_lace_empty:\n"
    "  mov x0, x4\n"
    "Lveil_lace_done:\n"
    "  mov x1, #0\n"
    "Lveil_lace_return:\n"
    "  ret\n"
    "Lveil_lace_accept:\n"
    "  cbz x7, Lveil_lace_loop\n"
    "  eor x8, x7, #1\n"
    "  cbz x8, Lveil_lace_failed\n"
    "  ldr x8, [x2, x7]\n"
    "  cbnz x8, Lveil_lace_skip\n"
    "  add x8, x6, x5, lsl #24\n"
    "  str x8, [x2, x7]\n"
    "  str x7, [x3]\n"
    "  add x3, x3, #8\n"
    "  add x4, x4, #1\n"
    "Lveil_lace_skip:\n"
    "  add x6, x6, #1\n"
    "  b Lveil_lace_next\n"
    "Lveil_lace_failed:\n"
    "  mov x0, #1\n"
    "  mov x1, x5\n"
    "  b Lveil_lace_return\n"
    "Lveil_lace_next:\n"
    /* END Arm64 */
    VEIL_LACE_SIZE
    "  cbz x6, Lveil_lace_expand\n"
    "  ldr x8, [x2]\n"
    "  ldp x7, x8, [x8]\n"
    "  cmp x6, x7\n"
    "  mov x7, #0\n"
    "  b.hs Lveil_lace_accept\n"
    "  ldr x7, [x8, x6, lsl #3]\n"
    "  sub x7, x7, #1\n"
    "  lsl x7, x7, #2\n"
    "  b Lveil_lace_accept\n"
    "Lveil_lace_expand:\n"
    "  stp x0, x1, [sp, #-64]!\n"
    "  stp x2, x3, [sp, #16]\n"
    "  stp x4, x5, [sp, #32]\n"
    "  stp x6, x30, [sp, #48]\n"
    "  mov x0, sp\n"
    "  bl " VEIL_LACE_SYM(veil_lace_row) "\n"
    "  mov x7, x0\n"
    "  ldp x6, x30, [sp, #48]\n"
    "  ldp x4, x5, [sp, #32]\n"
    "  ldp x2, x3, [sp, #16]\n"
    "  ldp x0, x1, [sp], #64\n"
    "  b Lveil_lace_accept\n"
);
#else
#error "Lace assembly requires x86-64 System V or AArch64 AAPCS64"
#endif
#undef VEIL_LACE_SYM
#undef VEIL_LACE_TYPE
#undef VEIL_LACE_SIZE

typedef struct {
    size_t length;
    lean_object **items;
    lean_object *expand, *row, *error;
    uint64_t *marks, *queue, *initial;
    size_t capacity, bytes, roots, distinct;
} VeilLaceContext;

_Static_assert(offsetof(VeilLaceContext, length) == 0 && offsetof(VeilLaceContext, items) == 8,
               "Lace adapter requires the row length and data pointer in the first two words");

__attribute__((cold, noinline))
static lean_object *veil_lace_error(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

/* Reserve the entire zero-filled arena before calling lace. Pages are
   populated on demand. A smaller mapping may be needed under a virtual
   memory limit, but the addresses never change during the search.

   [context | capacity markers][roots slots | capacity slots][input roots]
   The FIFO seeds backwards into the roots slots and appends each new
   state at most once. A 2^30-state arena uses 16 GiB of virtual address
   space plus room for the roots. All byte offsets fit in the 40-bit key
   field of the parent log. */
static bool veil_lace_reserve(VeilLaceContext *ctx) {
#if defined(__linux__)
    const int flags = 0x02 | 0x20 | 0x4000; /* PRIVATE | ANONYMOUS | NORESERVE */
#elif defined(__APPLE__)
    const int flags = 0x02 | 0x1000; /* PRIVATE | ANON */
#else
    const int flags = MAP_PRIVATE | MAP_ANON;
#endif
    for (size_t cap = 1u << 30; cap; cap >>= 1) {
        size_t bytes = (1 + 2 * cap + 2 * ctx->roots) * sizeof(uint64_t);
        void *arena = mmap(NULL, bytes, 0x01 | 0x02, flags, -1, 0); /* READ | WRITE */
        if (arena == (void *)-1) continue;
        ctx->capacity = cap;
        ctx->bytes = bytes;
        ctx->marks = arena;
        ctx->queue = ctx->marks + cap + 1;
        ctx->initial = ctx->queue + ctx->roots + cap;
        ctx->marks[0] = (uintptr_t)ctx;
        return true;
    }
    return false;
}

static inline uint64_t veil_lace_key(VeilLaceContext *ctx, lean_object *id) {
    if (!lean_is_scalar(id) || !lean_unbox(id) || lean_unbox(id) > ctx->distinct + 1) {
        ctx->error = veil_lace_error("Invalid interned Lace state ID");
        return 1;
    }
    size_t index = lean_unbox(id);
    if (index > ctx->capacity) {
        ctx->error = veil_lace_error("Lace assembly exceeded the reserved capacity for distinct states");
        return 1;
    }
    if (index > ctx->distinct) ctx->distinct = index;
    return 8 * index;
}

/* Keep the array alive until the next expansion or final cleanup.
   Validate IDs in order before exposing the row to either adapter.
   Shared rows are read-only and duplicate positions are significant. */
__attribute__((used, noinline, visibility("hidden")))
uint64_t veil_lace_row(const VeilLaceFrame *frame) {
    VeilLaceContext *ctx = (VeilLaceContext *)(uintptr_t)frame->marks[0];
    if (ctx->row) {
        lean_dec(ctx->row);
        ctx->row = NULL;
    }
    lean_inc(ctx->expand);
    lean_object *result = lean_apply_2(ctx->expand, lean_box(frame->key / 8), lean_box(0));
    if (lean_io_result_is_error(result)) {
        ctx->error = result;
        return 1;
    }
    lean_object *reply = lean_io_result_get_value(result);
    if (lean_is_scalar(reply)) {
        lean_dec(result);
        return 1;
    }
    ctx->row = lean_ctor_get(reply, 0);
    lean_inc(ctx->row);
    lean_dec(result);
    ctx->length = lean_array_size(ctx->row);
    if (ctx->length >= (1u << 24)) {
        ctx->error = veil_lace_error("Lace assembly requires fewer than 2^24 successes per row");
        return 1;
    }
    ctx->items = lean_array_cptr(ctx->row);
    if (!ctx->length) return 0;
    for (size_t i = 0; i < ctx->length; ++i)
        if (veil_lace_key(ctx, ctx->items[i]) == 1) return 1;
    return 8 * lean_unbox(ctx->items[0]);
}

/* Extract only the failing ancestry. The compiled model recovers the
   corresponding labels, states, assertion step and nondeterministic picks. */
static lean_object *veil_lace_decode(VeilLaceContext *ctx, VeilLaceResult result) {
    lean_object *indices = lean_mk_empty_array();
    if (result.code == 1) {
        uint64_t key = result.bad;
        for (size_t left = ctx->distinct; ; --left) {
            if (!left || !key || (key & 7) || key / 8 > ctx->distinct) goto malformed;
            uint64_t mark = ctx->marks[key / 8];
            if (mark < (1u << 24)) {
                if (!mark || mark > ctx->roots) goto malformed;
                indices = lean_array_push(indices, lean_box(ctx->roots - mark));
                break;
            }
            indices = lean_array_push(indices, lean_box(mark & 0xffffff));
            key = mark >> 24;
        }
    }
    lean_object *answer = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(answer, 0, lean_box(result.code));
    lean_ctor_set(answer, 1, indices);
    return lean_io_result_mk_ok(answer);
malformed:
    lean_dec(indices);
    return veil_lace_error("Invalid Lace assembly marker chain");
}

LEAN_EXPORT lean_obj_res veil_lace_compiled(lean_obj_arg roots, lean_obj_arg expand) {
    VeilLaceContext ctx = { .expand = expand, .roots = lean_array_size(roots) };
    if (ctx.roots >= (1u << 24)) {
        ctx.error = veil_lace_error("Lace assembly requires fewer than 2^24 initial states");
    } else if (!veil_lace_reserve(&ctx)) {
        ctx.error = veil_lace_error("Lace assembly cannot reserve queue and marker storage");
    }
    for (size_t i = 0; !ctx.error && i < ctx.roots; ++i)
        ctx.initial[i] = veil_lace_key(&ctx, lean_array_get_core(roots, i));
    lean_dec(roots);
    lean_object *reply = ctx.error;
    if (!reply) {
        VeilLaceResult result = veil_lace_fifo(UINT64_MAX, ctx.queue + ctx.roots,
                                               ctx.marks, ctx.initial, ctx.roots);
        reply = ctx.error ? ctx.error : veil_lace_decode(&ctx, result);
    }
    if (ctx.marks) munmap(ctx.marks, ctx.bytes);
    lean_dec(ctx.expand);
    if (ctx.row) lean_dec(ctx.row);
    return reply;
}
