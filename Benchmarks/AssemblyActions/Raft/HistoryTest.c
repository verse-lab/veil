#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { const W *ptr; W count; } Slice;
typedef struct { W insert, suffix; } Result;
extern Result raft_history(const W *, W, const Slice *, W);

static int compare(const W *a, W n, const W *b, W m) {
    for (W i=0; i<n && i<m; ++i)
        if (a[i]!=b[i]) return a[i]<b[i] ? -1 : 1;
    return n==m ? 0 : (n<m ? -1 : 1);
}

void test_raft_history(size_t n) {
    W *values = malloc(n*8*sizeof(W));
    Slice *table = malloc(n*sizeof(Slice));
    assert(n && values && table);
    for (W i=0; i<n; ++i) {
        W *p = values+8*i;
        for (W j=0; j<8; ++j) p[j] = j;
        p[3] = 2*i;
        table[i]=(Slice){p, 4+2*(i%3)};
    }
    for (W k=0; k<8000; ++k) {
        W i = (k*1033+1)%n, size = k%7 ? n : k%n;
        W q[8]={0,1,2,2*i+(k%2),4,5,6,7}, length = 2*(k%5);
        if (k%13==0) q[3] = INT64_MAX;
        Result r = raft_history(q,length,table,size);
        W pos=0;
        int cmp=1;
        while (pos<size) {
            cmp=compare(q,length,table[pos].ptr,table[pos].count);
            if (cmp<=0) break;
            ++pos;
        }
        assert(r.suffix==size-pos && r.insert==(cmp!=0));
    }
    printf("%zu recorded logs, 8000 history searches\n", n);
    free(table);
    free(values);
}
