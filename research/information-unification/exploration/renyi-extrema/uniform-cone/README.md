# Unlimited outputs with one active quadratic direction

Start with [the statement and proof](pressure.md). It rules out a
negative shifted multiplier in a maximizing independent basis with
an active quadratic direction. The result uses the exceptional-row
contact theorem and the relaxed optimum cited there. It does not by
itself cover bases consisting entirely of ordinary columns.

The [quadratic identities](quadratic.md) provide the local reductions.
For shifts through 0.1, [smallh.md](smallh.md) proves the middle
dimensions and [secants.md](secants.md) covers the others. The latter
reuses the regular part of [the ordinary certificate](../uniform-ordinary/low.md).
Larger shifts use a directed two-row inequality with a tilted
probability law. These proofs use finite interval checks outside Lean.

## Reproduction

Use C++17, pkg-config, MPFR, GMP and Python 3. Run the following in
this directory, keeping the sibling directories and certified input
log in place.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay.sh
sh cone.sh --short-only
sh cone.sh --pressure-only
~~~

The first replay is for the earlier near-two argument. The full
`sh cone.sh` combines the two additional replays. To restrict
the directed comparison to a range, use for instance
`sh cone.sh --pressure-only 73 74`. The two bounds count ordinary
indices, one fewer than the input count. All stages run sequentially.

* [short.log](short.log) records the singleton test on 748,080 boxes,
  the secant test with 1,042 terminal intervals and 423 dimension
  checks, and 356 weak-row reruns.
* [pressure.log](pressure.log) records 18,695 certified shift slabs
  and 25,312,808 terminal boxes including pruned boxes for ordinary
  counts 2 through 422. Count 423 follows directly from the strict
  relaxation bound. The current driver checks this last
  ordering and the slab width implied by the schedule. A full
  sequential replay at all 422 counts reproduced every logged line
  after these additions.

The earlier certificate in [weak.log](weak.log) uses the regular
checks referenced in [smallh.md](smallh.md). Those and the ordinary
certificate have their own replay instructions. In particular this
directory consumes [the relaxed bounds](../uniform-small/all.log)
and does not regenerate them.

