#include <stdint.h>
#include <stdio.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { W packed, inner; } Cursor;
extern Cursor raft_cursor(W phase, W outer, W inner, W n);

void test_raft_cursor(size_t n) {
    W phase=0, outer=0, inner=0, count=0;
    for (W tag=0;tag<7;++tag)
    for (W i=0;i<n;++i)
    for (W j=0;j<((tag==2 || tag==3) ? n : 1);++j) {
        assert(tag==phase && i==outer && j==inner);
        Cursor next=raft_cursor(phase,outer,inner,n);
        outer=next.packed>>3;
        phase=next.packed-(outer<<3);
        inner=next.inner;
        ++count;
    }
    assert(phase==7 && !outer && !inner && count==5*n+2*n*n);
    printf("%zu servers, %zu parameterized labels\n", n, (size_t)count);
}
