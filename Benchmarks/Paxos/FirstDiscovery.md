# First discovery in the Paxos search

The [Paxos benchmark](README.md) can decide locally whether an edge would
enqueue its target in a sequential FIFO search with exact state equality.
Each queue entry carries a mask summarizing its discovery path. Workers can
then concatenate their output in input order without consulting a shared
visited table.

The derivation below uses the [four Veil actions](../../Examples/TLA/Paxos.lean)
and their enumeration order. The [Lean history lemmas](History.lean) prove
the local state reconstruction. The discovery argument is informal.

## What identifies a path?

Call the addition of a distinct message an **event**. Each row orders
events by phase as shown, then by the listed indices in ascending order.

| Event | Message | Order within the phase |
| --- | --- | --- |
| `1a[b]` | Prepare | Ballot |
| `1b[a,b]` | Promise | Acceptor, then ballot |
| `2a[b,v]` | Propose | Ballot, then value |
| `2b[a,b]` | Vote | Acceptor, then ballot |

Several choices can produce the same proposal. Count every success but
consider only the first copy for discovery. Count repeated votes as
self-loops. Every other transition adds exactly one message to the initially
empty set, so a target with `k` messages has shortest path length `k`.

The event set determines the state. Each ballot has at most one proposal,
which fixes the value of every vote there. For each acceptor the promises
and votes form a chain in increasing ballot order, promise before vote on
ties. A promise raises `maxBal` strictly. A vote can match it or raise it.
Consequently the payload of a promise at `b` records precisely the highest
vote of that acceptor **strictly below** `b`, or no vote if there is none.
No later event can change that history. The same chain determines the
current `maxBal`, `maxVBal` and `maxVal`.

FIFO discovery chooses the **lexicographically first shortest sequence**.
Induct over layers. Parents arrive in order of their first sequences, and
rows extend each parent in event order. A later path to the same parent
cannot improve an extension since both paths permit the same suffix.

## Why greedy ordering works

Fix a reachable target. An outstanding target event is **ready** when it
can run now without skipping any earlier member of its acceptor's target
chain. A prepare is always ready. A promise also needs its prepare, a vote
needs its proposal, and a proposal needs a set of replies witnessing the
legality of its particular value.

Once ready, an event stays ready while other target events run in chain
order. In particular, adding a reply never disables a proposal. The
proposer can select exactly the old witness's responders. Their recorded
votes stay fixed, so the same quorum and highest prior vote still work.

Take any completion and move the first ready event in row order to the
front. Its prerequisites already hold and it bypasses no local predecessor.
Every intervening event retains its prerequisites, including proposals
that now follow an extra reply. The new sequence still completes. Repeating
this exchange proves that the greedy ordering gives the first sequence.

## When can an edge be appended?

Let `P` be the first sequence to a parent and `e` a new event enabled
there. In the target of `P + e`, any local chain containing `e` ends
with it. At each prefix of `P`, the old events therefore have unchanged
readiness. The only possible change to the greedy choice is to pick `e`
earlier.

**Reject the edge if and only if some step of `P` chose an event later in
row order than an already ready `e`.** Readiness refers to the extended
target. For example, a proposal may enable a vote before that acceptor
promises at the same ballot. If both events belong to the target, the
vote becomes ready only after the promise. Voting first would preclude it.

## A mask update per discovery

For the table below, track the set of blocked events. Start with the
empty set. [The implementation](discovery.h) stores the complement,
so a 1 allows discovery. Apply ordinary protocol guards first. Only
enabled, distinct events need a meaningful bit. Each accepted child
inherits its own copy of the parent's mask with these changes.

| Child event | Prepare bits | Promise bits | Proposal bits | Vote bits |
| --- | --- | --- | --- | --- |
| `1a[b]` | Block lower ballots | Keep | Keep | Keep |
| `1b[a,b]` | Block all | Block smaller acceptor IDs | Keep | Clear for `a` |
| `2a[b,v]` | Block all | Block all | Block lower ballots | Keep |
| `2b[a,b]` | Block all | Block all except `a`, clear for `a` | Replace with all enabled proposal events in the parent | For each ID below `a`, block all already proposed ballots. Clear for `a`. Keep larger IDs |

“Block” adds to the old blocked set. “Replace” uses the **full** row
before filtering for discovery. The four ballots of the last acceptor's
votes can never be blocked, so the four-ballot instance needs
`4 + 12 + 12 + 8 = 36` stored bits. Sharing promise flags across ballots
of the same acceptor reduces this to 27 bits.

The updates implement the append test for each event kind.

* **Prepares** were ready from the start. Only an increasing prefix of
  prepares can precede a newly appended prepare.
* **Promises** follow their prepares and earlier local events. A proposal
  comes later in row order than every promise. A vote delays readiness
  only for its own acceptor. Between votes, promises must respect acceptor
  order, and the protocol enforces each acceptor's ballot order.
* **Proposals** must precede any vote at which their value was already
  possible. A vote cannot change the prior votes recorded in existing
  replies. After a vote the full enabled set therefore captures every
  earlier missed opportunity. Additional replies can enable new values.
  Once a proposal occurs, all promises are blocked until the next vote,
  so proposals within that interval must be in increasing ballot order.
* **Votes** can be blocked only by votes of larger acceptor IDs. A new
  local promise or vote clears those blocks because the appended vote
  must follow it. A newly proposed ballot was unavailable during the
  earlier competition.

Each child has exactly one first sequence. Concatenating the accepted
children of contiguous parent ranges in range order thus gives the same
next FIFO layer. The test applies edge by edge, so it also preserves the
discovery order and counts when fuel runs out partway through a layer.
