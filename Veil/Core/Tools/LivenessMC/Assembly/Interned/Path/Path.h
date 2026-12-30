#ifndef VEIL_LASSO_PATH_H
#define VEIL_LASSO_PATH_H

#include <stdint.h>
typedef uint64_t Word;
typedef struct { Word *target; Word low, high; } PathEdge;
Word lasso_pick(const PathEdge *row, Word n, Word low, Word high);
typedef struct { Word match; const PathEdge *edge; } Probe;
Probe lasso_probe(const PathEdge *row, Word n, Word low, Word high, Word *source, Word *target);

typedef struct PathSlot { Word *target; struct PathSlot *parent; } PathSlot;
PathSlot *lasso_enqueue(const PathEdge *row, Word n, PathSlot *tail, PathSlot *parent, Word domain, Word visited);

Word **lasso_restore(const PathSlot *tip, Word **end);
typedef struct { PathSlot *head, *stop, *tail, *probe; } BfsCursor;
enum { BFS_EMPTY, BFS_PROBE, BFS_EXPAND, BFS_FOUND };
Word lasso_bfs(const PathEdge *row, Word n, BfsCursor *cursor, Word phase, Word domain, Word visited);

typedef struct { Word *src; Word low, high; Word **top; Word *first, *second; Word **base; } Stitch;
enum { CYCLE_DONE, CYCLE_ANY, CYCLE_SEEK, CYCLE_LINK, CYCLE_BACK };
Word lasso_stitch(Stitch *ctx, Word phase, void *response, void *edge);

typedef struct { Word **first, **end; } PathResult;
PathResult lasso_emit(const PathSlot *tip, Word **tail, Word *fallback);

Word lasso_shape(Word **roots, Word n, Word **stem, Word **stem_end, Word **loop, Word **loop_end);

typedef struct { Word property, alive, seen; } Summary;
typedef struct { Word selected, failed; } Selection;
Selection lasso_accept(const Word *packed, Word options, Word groups, const Summary *summary, Word required);

typedef struct { Word **head, **stop, *close, *target; Summary tally; } Validation;
enum { INVALID, VERIFY_EDGE, VERIFIED };
Word lasso_validate(Validation *v, Word present, Word admitted, Word property, Word alive, Word seen);

typedef struct {
    Word phase; Word **roots, n, **stem, round, **stemEnd, **loop, **loopEnd;
    const Word *spec; Word options, groups, required, live;
    Validation cursor;
    Word present, admitted; Summary labels;
} Report;
/* Set phase and round to zero for a fresh call. Answer a stem query
   with present, or a loop query with present, admitted and labels.
   The requested edge is (cursor.head[-1], cursor.target). */
enum { REJECTED, STEM_EDGE, LOOP_EDGE, ACCEPTED = 4 };
Word lasso_report(Report *report);

typedef struct {
    Word phase; const PathEdge *row; Word count; Word *source, mode, domain, stamp;
    PathSlot *queue; Word *anchor; const PathEdge *roots; Word numRoots;
    Stitch control; BfsCursor cursor; const PathEdge *selected;
} Builder;
/* Supply SCC roots in Lean hash-set iteration order. Start phase, mode
   and the visit stamp at zero. A BFS_PROBE or BFS_EXPAND reply requests
   the SCC-filtered row for source. The controller consumes that row in
   the next invocation. At CYCLE_READY read [control.base, control.top). */
enum { CYCLE_READY = 4 };
Word lasso_reconstruct(Builder *job);

/* Supply the same rows until job->phase == CYCLE_READY. At that
   return the status already belongs to validation. Continue with
   lasso_report, answering its queries in report. */
Word lasso_begin_report(Builder *job, Report *report);

#endif
