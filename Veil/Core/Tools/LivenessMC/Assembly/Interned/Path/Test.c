#include "Path.h"
#include <assert.h>
#include <stdio.h>
#include <inttypes.h>

static void check_pick(void) {
    Word src[2] = {0}, dst[2] = {0};
    assert(lasso_probe(NULL, 0, 0, 0, src, src).match);
    assert(!lasso_probe(NULL, 0, 0, 0, src, dst).match);
    PathEdge row[] = {{0, 0, 0}, {0, 1, 0}, {0, 1, 2}, {0, 0, UINT64_C(1) << 63}};
    assert(!lasso_pick(NULL, 0, -1, -1));
    for (Word n = 0; n <= 4; ++n) {
        for (Word i = 0; i < 128; ++i) {
            Word mask = UINT64_C(1) << (i % 64), lo = i < 64 ? mask : 0, hi = i < 64 ? 0 : mask;
            Word j = 0;
            while (j < n && !(row[j].low & lo) && !(row[j].high & hi)) ++j;
            assert(lasso_pick(row, n, lo, hi) == n - j);
            Probe edge = lasso_probe(row, n, lo, hi, src, NULL);
            assert(edge.match == n - j && edge.edge == row + j);
            Probe first = lasso_probe(row, n, lo, hi, NULL, NULL);
            assert(first.match == n && first.edge == row);
        }
    }
    assert(lasso_pick(row, 4, -1, -1) == 3);
    assert(!lasso_pick(row, 4, 0, 0));
}

static void check_enqueue(void) {
    const Word gen = UINT64_MAX - 2, stamp = UINT64_MAX - 1;
    Word a[] = {0, gen}, b[] = {0, gen}, c[] = {0, 0}, d[] = {0, gen};
    PathEdge row[] = {{a,0,1},{c,1,1},{a,0,1},{b,1,1},{c,0,0},{d,0,0},{d,0,0}};
    PathSlot q[6] = {0};
    assert(lasso_enqueue(NULL, 0, q, NULL, gen, stamp) == q);
    PathSlot *next = lasso_enqueue(row, 3, q, NULL, gen, stamp);
    assert(next == q + 2 && q[0].target == a && q[1].target == a);
    assert(!q[0].parent && !q[1].parent && a[0] == stamp && !c[0]);
    next = lasso_enqueue(row, 7, next, q, gen, stamp);
    assert(next == q + 4 && q[2].target == b && q[3].target == d);
    assert(q[2].parent == q && q[3].parent == q && b[0] == stamp && d[0] == stamp);
    assert(lasso_enqueue(row, 7, next, q + 1, gen, stamp) == next);
    assert(!q[4].target && !q[4].parent && !c[0]);
    next = lasso_enqueue(row + 5, 2, next, q + 3, gen, 0);
    assert(next == q + 5 && q[4].target == d && q[4].parent == q + 3 && !d[0]);
    assert(!q[5].target && !q[5].parent);
    Word *out[5] = {0};
    assert(lasso_restore(NULL, out + 4) == out + 4);
    assert(lasso_restore(q + 4, out + 4) == out + 1);
    assert(!out[0] && out[1] == a && out[2] == d && out[3] == d && !out[4]);
}

static void check_bfs(void) {
    const Word gen = 13;
    Word a[] = {0, gen}, b[] = {0, gen}, c[] = {0, gen}, d[] = {0, gen}, z[] = {0, 0};
    PathEdge roots[] = {{z,0,0},{a,0,0},{a,0,0},{b,0,0}};
    PathEdge ra[] = {{c,0,0},{b,0,0},{z,0,0}}, rb[] = {{c,0,0},{d,0,0}};
    for (Word test = 0; test < 5; test++) {
        PathSlot q[10] = {0};
        BfsCursor ctx = {q, q, q, NULL};
        Word *target[] = {a, b, c, d, z};
        Word stamp = test+1;
        Word n = lasso_bfs(roots, 4, &ctx, 0, gen, stamp), probes = 0, expansions = 0;
        while (n == BFS_PROBE || n == BFS_EXPAND) {
            assert(probes+expansions < 12);
            if (n == BFS_PROBE) {
                Word *v = ctx.probe->target;
                probes++;
                Probe hit = lasso_probe(NULL, 0, 0, 0, v, target[test]);
                n = lasso_bfs(NULL, hit.match, &ctx, n, gen, stamp);
            } else {
                Word *v = ctx.head->target;
                expansions++;
                n = lasso_bfs(v == a ? ra : rb, v == a ? 3 : 2, &ctx, n, gen, stamp);
            }
        }
        Word expect_probes[] = {1,3,4,5,5}, expect_expansions[] = {0,0,3,3,5};
        assert(probes == expect_probes[test] && expansions == expect_expansions[test]);
        if (test == 4) {
            assert(n == BFS_EMPTY);
        } else {
            assert(n == BFS_FOUND);
            Word *out[3];
            Word **start = lasso_restore(ctx.probe, out + 3);
            assert(start == out + (test < 2 ? 2 : 1));
            assert(out[2] == target[test]);
            if (test >= 2) assert(out[1] == (test == 2 ? a : b));
        }
    }
    PathSlot q[1];
    BfsCursor ctx = {q,q,q,NULL};
    assert(lasso_bfs(NULL, 0, &ctx, 0, gen, 7) == BFS_EMPTY);
    assert(lasso_bfs(roots, 1, &ctx, 0, gen, 7) == BFS_EMPTY);
}

static void check_stitch(void) {
    Word a[] = {0, 1}, b[] = {0, 1}, c[] = {0, 1};
    Word *out[10];
    PathEdge ab = {b,5,0}, bc = {c,1,UINT64_C(1)<<63};
    Stitch s = {a,5,UINT64_C(1)<<63,out,NULL,NULL,out};
    assert(lasso_stitch(&s, 0, NULL, NULL) == CYCLE_SEEK);
    assert(lasso_stitch(&s, CYCLE_SEEK, NULL, NULL) == CYCLE_DONE && s.top == out);
    assert(lasso_stitch(&s, CYCLE_SEEK, out + 1, &ab) == CYCLE_SEEK);
    assert(s.top == out + 1 && s.low == 0 && s.high == bc.high && s.src == b);
    Stitch miss = s;
    assert(lasso_stitch(&miss, CYCLE_SEEK, NULL, NULL) == CYCLE_DONE && miss.top == out);
    assert(lasso_stitch(&s, CYCLE_SEEK, out + 2, &bc) == CYCLE_BACK);
    assert(s.top == out + 2 && s.low == 0 && s.high == 0 && s.src == c);
    assert(lasso_stitch(&s, CYCLE_BACK, out + 4, NULL) == CYCLE_DONE && s.top == out + 3);
    s = (Stitch){a,0,0,out,NULL,NULL,out};
    assert(lasso_stitch(&s, 0, NULL, NULL) == CYCLE_ANY);
    assert(lasso_stitch(&s, CYCLE_ANY, NULL, NULL) == CYCLE_DONE && s.top == out);
    assert(lasso_stitch(&s, CYCLE_ANY, b, c) == CYCLE_LINK && s.first == b && s.second == c);
    assert(lasso_stitch(&s, CYCLE_LINK, out + 2, NULL) == CYCLE_BACK && s.src == c);
    assert(lasso_stitch(&s, CYCLE_BACK, out + 5, NULL) == CYCLE_DONE && s.top == out + 4);
}

/* Exercise the complete callback sequence with rows generated on demand.
   Two of the three edges carry distinct marks on opposite mask halves. */
static void check_cycle(Word marked) {
    Word v[3][3] = {{0,1,0},{0,1,1},{0,1,2}}, *out[10] = {0}, *anchor = v[2];
    PathEdge order[] = {{v[1],0,0},{v[2],0,0},{v[0],0,0}};
    Stitch s = {anchor,marked,marked << 63,out,NULL,NULL,out};
    Word phase = lasso_stitch(&s, 0, NULL, NULL), round = 0;
    while (phase != CYCLE_DONE) {
        assert(++round <= 4);
        PathSlot q[8];
        BfsCursor b = {q,q,q,NULL};
        PathEdge seed = {s.src,0,0}, row;
        Word any = phase == CYCLE_ANY;
        Word *target = phase == CYCLE_LINK ? s.first : phase == CYCLE_BACK ? anchor : NULL;
        Word step = lasso_bfs(any ? order : &seed, any ? 3 : 1, &b, 0, 1, round);
        Probe hit = {0};
        while (step == BFS_PROBE || step == BFS_EXPAND) {
            Word *src = (step == BFS_PROBE ? b.probe : b.head)->target;
            Word i = src[2];
            row = (PathEdge){v[(i+1)%3], i == 0, (Word)(i == 1) << 63};
            if (step == BFS_PROBE) {
                hit = lasso_probe(&row, 1, s.low, s.high, any ? NULL : src, target);
                step = lasso_bfs(NULL, hit.match, &b, step, 1, round);
            } else {
                step = lasso_bfs(&row, 1, &b, step, 1, round);
            }
        }
        assert(step == BFS_FOUND);
        if (any) {
            phase = lasso_stitch(&s, phase, b.probe->target, hit.edge->target);
        } else {
            PathResult p = lasso_emit(b.probe, s.top, s.src);
            assert(p.first == s.top && p.end > p.first);
            phase = lasso_stitch(&s, phase, p.end, phase == CYCLE_SEEK ? &row : NULL);
        }
    }
    assert(s.top == out + 3 && out[0] == anchor && out[1] == v[0] && out[2] == v[1]);
    Word *stem[] = {v[0],v[1],v[2]}, *roots[] = {v[2],v[0]};
    assert(lasso_shape(roots,2,stem,stem+3,out,s.top));
    assert(!lasso_shape(roots,1,stem,stem+3,out,s.top));
    assert(!lasso_shape(roots,0,stem,stem+3,out,s.top));
    assert(!lasso_shape(roots,2,stem,stem+2,out,s.top));
    assert(!lasso_shape(roots,2,stem,stem,out,s.top));
    assert(!lasso_shape(roots,2,stem,stem+3,out,out));
    PathResult missing = lasso_emit(NULL, s.top, anchor);
    assert(missing.first == out + 3 && missing.end == out + 4 && out[3] == anchor);
}

static void check_accept(void) {
    /* Three options in two groups. Bit 1 is the mandatory last group. */
    const Word layout[] = {4,1, 0,2, 1,4, 5,2};
    Summary x = {11,7,5};
    Selection r = lasso_accept(layout,3,2,&x,3);
    assert(!r.failed && r.selected == 3);
    assert(lasso_accept(layout,3,2,&x,7).failed);
    x.seen = 1;
    r = lasso_accept(layout,3,2,&x,3);
    assert(!r.failed && r.selected == 6);
    x.alive = 5;
    assert(lasso_accept(layout,3,2,&x,3).failed);
    x.seen = 0;
    assert(lasso_accept(layout,3,2,&x,3).failed);
    assert(!lasso_accept(NULL,0,0,&x,0).failed);
}

static void check_validate(void) {
    Word a = 0, b = 1, c = 2;
    Word *cycle[] = {&a,&b,&c};
    for (Word n = 0; n <= 3; n++) for (Word closed = 0; closed < 2; closed++) {
        Validation v = {cycle,cycle+n,closed ? &a : NULL,NULL,{0,7,0}};
        Word phase = lasso_validate(&v,1,1,0,UINT64_MAX,0), i = 0;
        while (phase == VERIFY_EDGE) {
            assert(i < n && v.head[-1] == cycle[i] && v.target == cycle[(i+1)%n]);
            Validation bad = v;
            assert(lasso_validate(&bad,0,1,0,0,0) == INVALID);
            assert(lasso_validate(&bad,1,0,0,0,0) == INVALID);
            phase = lasso_validate(&v,1,1,1ULL << i,~(1ULL << i),2ULL << i);
            i++;
        }
        assert(phase == VERIFIED && i == (n && !closed ? n-1 : n));
        Word low = (1ULL << i)-1;
        assert(v.tally.property == low && v.tally.alive == (7^low) && v.tally.seen == (low << 1));
    }
}

static void check_report(void) {
    Word a = 0, b = 1, c = 2;
    Word *cycle[] = {&a,&b,&c}, *stem[] = {&c,&a}, *roots[] = {&b,&c};
    const Word layout[] = {4,1, 0,2, 1,4, 5,2};
    for (Word test = 0; test < 11; test++) {
        Report r = {.roots = roots, .n = 2, .stem = stem, .stemEnd = stem + 2,
                    .loop = cycle, .loopEnd = cycle + 3, .spec = layout,
                    .options = 3, .groups = 2, .required = 7, .live = 7};
        if (test == 1) r.n = 1;
        if (test == 2) r.stemEnd--;
        if (test == 3) r.loopEnd = cycle;
        if (test == 4) r.stemEnd = stem;
        if (test == 5) r.required = 15;
        if (test == 10) r.loopEnd = cycle + 1, r.required = 1;
        Word steps = 0, phase;
        while ((phase = lasso_report(&r)) == STEM_EDGE || phase == LOOP_EDGE) {
            assert(++steps <= 4 && r.phase == phase && r.round == phase);
            Word i = *r.cursor.head[-1];
            if (phase == STEM_EDGE) {
                assert(steps == 1 && i == 2 && r.cursor.target == &a);
                r.present = test != 6;
            } else {
                assert(steps == 2 + i && r.cursor.target == cycle[(i+1)%(r.loopEnd-r.loop)]);
                r.present = test != 7 || i;
                r.admitted = test != 8 || i != 2;
                r.labels = (Summary){1ULL << i, test == 9 ? 5 : 7, 1ULL << i};
            }
        }
        assert(phase == (test == 0 || test == 10 ? ACCEPTED : REJECTED));
        if (test >= 1 && test <= 4) assert(!steps);
        if (test == 0) assert(steps == 4);
        if (test == 10) assert(steps == 2);
    }
}

static void check_builder(void) {
    for (Word test = 0; test < 6; test++) {
        Word v[3][3] = {{0,1,0},{0,1,1},{0,1,2}}, *out[16] = {0}, *anchor = v[2];
        PathEdge order[] = {{v[1],0,0},{v[2],0,0},{v[0],0,0}}, edge;
        PathSlot queue[8];
        Word marked = (test == 1 || test == 3 || test == 5);
        Builder job = {.domain=1, .queue=queue, .anchor=anchor, .roots=order, .numRoots=3,
                       .control={anchor,marked,marked << 63,out,NULL,NULL,out}};
        Word phase, calls = 0;
        while ((phase = lasso_reconstruct(&job)) != CYCLE_READY) {
            assert(++calls < 50 && job.phase == phase);
            assert(phase == BFS_PROBE || phase == BFS_EXPAND);
            Word i = job.source[2];
            assert(i < 3 && job.source == v[i]);
            edge = (PathEdge){test == 4 ? v[i] : v[(i+1)%3],
                              i == 0, (Word)(i == 1 && test != 5) << 63};
            job.row = &edge;
            job.count = (test != 2 && test != 3);
        }
        if (test < 2)
            assert(job.control.top == out+3 && out[0] == anchor && out[1] == v[0] && out[2] == v[1]);
        if (test == 2 || test == 3) assert(job.control.top == out);
        if (test == 4) assert(job.control.top == out+1 && out[0] == anchor);
        if (test == 5) assert(job.control.top == out+1 && out[0] == anchor);
    }
}

#ifdef VEIL_LASSO_HANDOFF
static void check_handoff(void) {
    for (Word test = 0; test < 4; test++) {
        Word v[3][3] = {{0,1,0},{0,1,1},{0,1,2}}, *out[8] = {0};
        Word *start = v[0], *anchor = v[2], *stem[] = {start,anchor};
        PathEdge roots[] = {{v[1],0,0},{v[2],0,0},{v[0],0,0}}, edge;
        PathSlot queue[6];
        Builder b = {.domain=1, .queue=queue, .anchor=anchor, .roots=roots, .numRoots=3,
                     .control={anchor,0,0,out,NULL,NULL,out}};
        /* Stale phase and bounds must not affect a fresh validation. */
        Report r = {.phase=LOOP_EDGE, .round=LOOP_EDGE, .roots=&start, .n=1,
                    .stem=stem, .stemEnd=stem+2, .loop=stem, .loopEnd=stem+2};
        Word phase, calls = 0;
        while (1) {
            phase = lasso_begin_report(&b,&r);
            if (b.phase == CYCLE_READY) break;
            assert(++calls < 50 && phase == b.phase && r.phase == LOOP_EDGE);
            assert(phase == BFS_PROBE || phase == BFS_EXPAND);
            Word i = b.source[2];
            assert(i < 3 && b.source == v[i]);
            edge = (PathEdge){v[(i+1)%3],0,0};
            b.row = &edge;
            b.count = test != 3;
        }
        assert(calls && r.loop == out && r.loopEnd == b.control.top);
        assert(r.loopEnd == out + (test == 3 ? 0 : 3));
        if (test == 3) { assert(phase == REJECTED); continue; }
        assert(out[0] == anchor && out[1] == start && out[2] == v[1]);
        assert(phase == STEM_EDGE && r.cursor.head[-1] == start && r.cursor.target == anchor);
        r.present = test != 1;
        Word checked = 0;
        while ((phase = lasso_report(&r)) == LOOP_EDGE) {
            assert(checked < 3 && r.cursor.head[-1] == out[checked]);
            assert(r.cursor.target == out[(checked+1)%3]);
            r.present = 1;
            r.admitted = test != 2 || checked != 2;
            checked++;
        }
        assert(checked == (test == 1 ? 0 : 3));
        assert(phase == (test == 0 ? ACCEPTED : REJECTED));
    }
}
#endif

static Word draw(Word x) {
    return (x*1103515245+12345)%2147483648ULL;
}

static Word bits(Word n) {
    return n >= 64 ? UINT64_MAX : (1ULL << n)-1;
}

static void trial(void) {
    Word seed, n, k, anchor;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &seed,&n,&k,&anchor) == 4) {
        assert(n && n <= 23 && k <= 128 && anchor < n);
        Word v[23][3] = {0}, *out[130*24] = {0};
        PathEdge order[23] = {0}, row[7];
        PathSlot queue[46];
        for (Word i = 0; i < n; i++) {
            Word root;
            assert(scanf("%" SCNu64, &root) == 1 && root < n);
            order[i].target = v[root];
            v[i][1] = 1;
            v[i][2] = i;
        }
        Builder job = {.domain=1, .queue=queue, .anchor=v[anchor], .roots=order, .numRoots=n,
                       .control={v[anchor],bits(k),bits(k > 64 ? k-64 : 0),out,NULL,NULL,out}};
        Word event, calls = 0;
        while ((event = lasso_reconstruct(&job)) != CYCLE_READY) {
            assert(++calls < 20000 && (event == BFS_PROBE || event == BFS_EXPAND));
            Word a = job.source[2], x = draw(seed*131+a);
            job.row = row;
            job.count = x/8%7;
            for (Word i = 0; i < job.count; i++) {
                x = draw(x);
                Word b = x/256%n, y = draw(seed*47+a*211+b);
                row[i] = (PathEdge){v[b],0,0};
                for (Word m = 0; m < k; m++)
                    if (draw(y+m*11)/256%5 == 1) {
                        if (m < 64) row[i].low |= 1ULL << m;
                        else row[i].high |= 1ULL << (m-64);
                    }
            }
        }
        for (Word **p = out; p < job.control.top; p++)
            printf("%s%" PRIu64, p == out ? "" : " ", (*p)[2]);
        putchar('\n');
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && argv[1][0] == 't') { trial(); return 0; }
#ifdef VEIL_LASSO_HANDOFF
    check_handoff();
#endif
    check_builder();
    check_report();
    check_validate();
    check_accept();
    check_cycle(0);
    check_cycle(1);
    check_stitch();
    check_bfs();
    check_enqueue();
    check_pick();
    puts("Lasso witness path tests passed");
    return 0;
}
