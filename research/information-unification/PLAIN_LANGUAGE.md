# What the work says, in ordinary language

Research directed by Willy Nilsson. Mathematical development, formalization,
implementation, writing and internal review by ChatGPT.

## The question running through the work

Imagine two sources of information. Both tell you the same amount on average.
One gives you a fairly steady trickle. The other usually tells you almost
nothing, then occasionally gives you something unusually revealing. Knowing
the average does not tell you how different those experiences can be.

The work asks what else you need to know to put a reliable limit on that
unevenness. In a physical system, it matters how unbalanced the system already
is and how much you change it. In an ordinary communication channel, the
number of possible input and output symbols matters, together with the fact
that the channel is being used at its best average rate. In a quantum
channel, the dimension gives a different kind of limit.

There is a common mathematical reason these results fit together. Each
possible event contributes some nonnegative amount to an information budget.
We can reweight the events by those contributions and ask where the budget
is being spent. The answer turns an average information quantity into a
bound on more extreme behavior. The exact reweighting and the different
resource constraints are proved in [the common argument](UNIFIED_ARGUMENT.md).
The weighting trick itself uses established mathematics; the specific
resource theorems and their combination are what this research investigates.

## Why a small physical change can be misleading

Suppose we compare two ways of preparing a tiny quantum system. It is tempting
to think that a small change in the preparation should give a small,
uniformly controlled change in its information statistics. Our explicit
two-level example shows that a bound proportional only to average information
needs another ingredient: how uneven the background spectrum already is.

The example keeps the contrast between the preparations fixed while making
the background increasingly unbalanced. The average relative information
shrinks, but its variance stays substantial. The variance divided by the
average therefore grows without limit. Lean checks the actual quantum
matrices, their logarithms, their spectra and this quantified failure of a
contrast-only proportional bound.

Once both resources are included, we get explicit universal bounds. We also
prove that the leading dependence on a large background is optimal: every
finite-dimensional system obeys the upper bound, and actual two-level systems
approach its leading coefficient. This last assertion is now a Lean theorem,
including the universal quantifiers and the matching construction.

We have now also checked the exact answer when the change between the two
preparations becomes very small. For each fixed background imbalance, the
proof gives the best possible coefficient controlling the fluctuations.
Every system obeys the limiting bound, and explicit two-level systems
approach it. Lean checks both sides, using a new proof of this step that
works directly with the quantum matrices.

## What the example means for actual observations

An information score becomes more useful when we can connect it to an
operational question. Here that question is: if somebody prepares one of two
states with equal probability, how many copies do you need to tell which
state they used?

For the same physical family, we calculate the best possible error among all
joint binary quantum measurements on the copies. Its difference from an
explicit pure-state formula is bounded by the copy count times an
exponentially small background term. In the relevant limit, the number of
copies grows like the square of the background parameter. Doubling a large
background therefore requires about four times as many copies to retain the
same limiting error, within this model and scaling regime.

The finite-copy inequality and that limit are now formalized in Lean. The
proof includes the actual tensor-product states and the optimization over
measurements. It does not merely verify a formula after assuming that the
formula describes the experiment. See [the finite-copy calculation](FINITE_SAMPLE.md).

## What classical and quantum channels can do at the same capacity

We compare channels with the same best average information rate. We then
look at a family of scores that place progressively more weight on unusually
informative events. These scores are called likelihood moments.

The classical result now has a complete Lean proof for the whole range of
orders treated by the finite envelope, including every actual capacity-
achieving input distribution and unused symbols. It gives a bound in terms
of capacity and the smaller input or output alphabet. The order-two bound
lies strictly below its displayed ceiling whenever capacity is positive.
That strictness is now proved for the entire claimed range of moment orders.

The latest refinement uses more of what we know about an individual
classical channel. An alphabet-size bound treats every channel with the
same number of symbols alike. The stronger bound accounts for how the
channel distributes its information cost across possible events. This
gives a tighter ceiling on the rare-event score, and Lean now checks the
whole argument, including symbols that are never used and events with
zero probability.

The quantum construction is also an actual matrix construction in Lean.
In dimension d, its order-two score can reach d at every positive capacity
up to the dimension's maximum capacity. No quantum ensemble in that
dimension can exceed d, so this optimization is exact. At capacity zero,
the score is one. That sharp distinction does not mean that tiny capacity
can secretly transmit a large average amount of information: capacity and
the rare-event score measure different features of the channel.

The separation already occurs with two outputs. An exact pair of two-level
quantum states has capacity about 0.323 bits and order-two score 2. Every
classical channel with the same capacity and smaller alphabet size two has
score below approximately 1.57914. These decimals are illustrations of exact
logarithmic expressions; positivity, capacity optimality, the scores and the
strict separation have formal proofs.

The larger-dimensional quantum asymptotic is now formalized in both
directions. Every channel obeys the leading upper bound, and explicit
channels with exactly the same prescribed capacity approach it. The
classical leading upper bound and its matching construction are formalized
too. There is also a sharp change when the score puts still more weight on
rare events. Beyond the threshold order, even a fixed classical alphabet
and an exactly fixed positive capacity cannot put any finite ceiling on
the score. The constructed channels can exceed any proposed ceiling while
remaining globally optimal for average information. Lean checks that
construction and its capacity exactly. Other limits have their own scope.
The [claim registry](claims.json) records the distinction precisely.

We have also finished the opposite limit: keep the quantum system's size
fixed and let its best average information rate shrink toward zero. The
proof identifies exactly how quickly each score can remain above its
uninformative value. Every system obeys the upper limit, and explicit
systems approach it while keeping precisely the required capacity. This
includes the smallest nontrivial quantum system, with two levels.

## The two sides meet in the same family of states

The extreme quantum capacity example uses pure states. We also construct a
version with a small uniform admixture so that every eigenvalue is positive.
For these same states, Lean computes capacity, likelihood moments and the
background spectral width, then applies the physical resource theorem.

This explains a useful apparent tension. If the background resource stays
bounded, the rare-event moment must return toward one as capacity goes to
zero. The pure-state family can keep the moment large at every positive
capacity because it lies at an unbounded spectral-width boundary. The
physical and capacity results therefore fit together through an explicit
construction. Lean also proves that the strict quantum–classical separation
survives a small positive admixture, and checks the approach to the pure
boundary together with its diverging background-width parameter.

## The new structural result

The remaining physical optimization originally ranged over quantum systems
of every finite size. We now have a complete written proof that its most
extreme values can be approached using a two-dimensional exceptional
component placed inside a large common background. This turns the unrestricted
matrix problem into an explicit optimization over just two real numbers.

The qualification about the common background matters. We are not claiming
that an ordinary normalized pair of two-level states always reaches the full
answer. A small exceptional component can carry the effect while the shared
background ensures the whole pair has the required normalization and resources.

The proof uses an unexpected connection. An intermediate three-dimensional
quantum calculation produces an ordinary probability distribution on a
simplex. A known theorem limiting information fluctuations of log-concave
distributions gives the sign needed to move the quantum optimizer to the
boundary, where it splits into smaller components. Separate internal reviews
rederived the difficult steps and found no substantive gap.

The latest step proves that the exceptional component can always use the
full allowed contrast. That removes one adjustable number from the search.
The two remaining numbers lie in bounded intervals, and the exceptional
component actually reaches a maximum there. The complete system approaches
that value through the shared-background construction.

Lean now checks the shared-background construction all the way through:
the matrices are normalized, they respect the stated resource limits, and
their fluctuation ratio approaches the exceptional component's value.
It also proves the exact answer when the first state's background is
completely uniform. That answer is approached by larger systems; each
individual finite example stays below it.

The full dimension reduction is a written theorem. Lean also checks the
actual matrix dimension bound, the boundary-minimum argument, the
canonical-variance ingredient and the scalar and probability-measure steps
of the contrast argument. The full
analytic chain still needs formalization. The maximizing two numbers have
not been expressed in a closed elementary formula. The derivation is in
[the dimension-two proof](FRONTIER_DIMENSION_TWO.md), with the preceding
[dimension-three proof](FRONTIER_DIMENSION_THREE.md) and the final
[contrast-saturation proof](FRONTIER_SATURATION.md) preserved in full.

## What has been established and what still needs review

The package now contains complete arguments, explicit examples, a large
formal library, reproducible diagnostics and exact claim-by-claim verification
records. The main formal additions cover the strict classical finite
envelope, both sides of the classical and quantum large-alphabet limits,
fixed-alphabet unboundedness beyond the threshold, actual quantum
constructions and support boundaries, the exact local and large-background
physical coefficients, and the connection to observation counts.

The tighter finite-contrast physical branch still depends on the established
BMV theorem. Its matrix differentiation is now formalized, while its positive
representing-measure theorem remains an external written input. The full frontier
reduction still has written steps. The sharp channel counterparts now have
complete formal proofs, including actual channels used at their best input
distribution. Independent
expert review is still needed to assess originality, significance and whether
the written arguments contain a missed issue. GitHub publication makes the
work inspectable; it is not journal acceptance.

The scientific value I would test next is the resource framework and the
new dimension reduction. Together they explain what controls fluctuations,
show which average quantities leave them uncontrolled, and reduce an
unbounded search over system sizes to a concrete finite problem. That is a
mathematical contribution within existing information theory and quantum
mechanics. The work does not introduce new physical dynamics.
