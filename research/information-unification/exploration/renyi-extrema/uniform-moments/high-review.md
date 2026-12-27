# Independent review of the binary lower bound

I found no substantive gap in [the high-order terminal proof](../uniform-largeorder/lower.md) for real \(t\ge32\) (moment order \(T=t+1\)). Its extension to all lower capacities uses the separate terminal comparison down to \(t_*\). At zero capacity the likelihood ratio is one almost surely, so no interior-prior assumption is needed there.

## One qualification to the equality statement

The last sentence of “Equality fixes the mixture weights” in [consequences.md](../uniform-largeorder/consequences.md) needs the condition \(t>t_*\) for the two interior atoms to be distinct. At \(t=t_*\), \(z_*=1/2\) and \(J(z_*)=0\). Merge those atoms to give \(\Pr(X=1/2)=(L-C)/L\). For example, a uniform-input channel with erasure probability \(1/2\) attains equality at \(C=L/2\), with posterior mass \(1/2\) at the center. Reading either separate probability literally would give \(1/4\). The high-order theorem is unaffected.

The revised note now combines those masses at the cutoff. The main manuscript treats this endpoint in the erasure theorem.

## Analytic checks

- The sign series for the contact derivative has one change of sign. Its scaled coefficient at \(n=1\) is \(4t^2(t-3)/(t-1)^2\). The cubic Taylor bound on \(1-(1-z)^T\) uses the negative fourth derivative and works for nonintegral orders. In the log-coordinate curvature estimate \(1-tzy\ge1-wy\ge0\), so replacing the other factor by \(e^{-wy}\) preserves the lower bound. The alternating terms decrease from degree one onward. Integrating the one-sided bound on \(R_2'\) in opposite directions gives the required signs on both sides.
- Recomputing both row entropies and the moment gives (3) with the displayed signs. The strictness margin is at least \([.5-.2735(.46)-.155(2.23)]d^2=.02854d^2\). At \(d=0\), equality requires \(Q=0\) almost surely. For distinct interior atoms the row constraint makes their weights equal, and the mean fixes the endpoint weights. The secant argument in Section 6 is strict for unequal likelihood laws since the stop-loss difference is convex within the symmetric support interval and nonnegative outside.

## Middle orders

I verified the [tilt identity and contact monotonicity](../uniform-largeorder/interface.md) and reviewed [terminal.cpp](terminal.cpp) statically, including directed rounding, tangency bracketing, the two local tests and the tail. For the derivative enclosures in \(r=v^2\), an even smooth function satisfies
\[
\partial_r^2 A(\sqrt r)=\tfrac18\int_0^1(1-y^2)A^{(4)}(y\sqrt r)\,dy .
\]
This explains the switch at \(t=4\) for \(\mathcal F\). The representation \(\mathcal G=T2^{-T}\int_{-1}^1(1+yv)^t\,dy\) gives \(\mathcal G_{rr}\ge0\). The local discriminant test \(2qb>e^2\) correctly compares \(P_0\ge b(r-u^2)^2/2\) with \(|R|\le e|r-u^2|\).

The first order box starts slightly below \(t_*\). Use the double zero in \(r\) only for the intended range \(t\ge t_*\). At the cutoff it follows from \(Tt2^{-T}=a/2\). A zero extension of \(u\) below the cutoff is safe for enclosing the box and does not imply stationarity there.

From `outputs/dec26-review/uniform-largeorder`, `python3 -B constants.py` passed 52 rational checks and `shasum -a 256 -c SHA256SUMS` passed all six entries. I did not independently rerun the MPFR search.
