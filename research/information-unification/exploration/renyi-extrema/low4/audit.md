# Audit of the two optimization steps

This is a self-check of [shell saturation](README.md) and [the shifted deletion bound](../low3/README.md). I found no obstruction in the multiplier step or the signed price bound. I did not repeat the directed computations for the shifted comparison or the classification of saturated maximizers.

## Why shell prices and scale derivatives can be imposed simultaneously

Use the shell proof's notation. At a maximizer all scales are positive and $\sum a_j=o(1)$, hence each feasible row has at least one entry above one. The objective above the baseline $h$ is $V=\sum v_j$. Denote the lower and upper cost bounds by $c=1-\varepsilon_d$ and 1. We need $c<1$ for the following argument. For $c=1$ the existing saturated theorem suffices.

With fixed scales the lower-cost axis rows have heights $R_j>1$ given by $A+a_j(\phi(R_j)-1)=c$. If $\sum r_j/R_j\le1$, strict convexity gives $F(r)<c$ except at the axis vertices. Averaging over feasible rows gives $\sum 1/R_j\ge1$. Equality forces every supported row to be an axis vertex and global rescaling by $1/c$ strictly increases $V>0$. Hence a finite set of feasible rows spans the mean in its interior, by adjoining to the axis rows the single-high rows with all other entries one.

Append finitely many feasible test rows with new nonnegative probability variables initially zero, including the spanning family. Tests can be continued smoothly as the scales move by solving at their high with derivative $a_j\log H>0$, keeping their original costs and other coordinates fixed. This works even on a boundary of the shell. Allow all original probabilities, scales and entries to vary. At a zero use $z=1-\phi(r)$ on the low branch. At zero its inverse has derivative zero, while the shifted gain has derivative $h$. Smooth first-order extensions through the chart boundary exist by taking the inverse equal to zero on the negative side and cost equal to $1-z$ there.

The following gives the constraint qualification explicitly.

* Use normalization and the centered means $a_j\sum p_i(r_{ij}-1)=0$ as equalities. Their differential has full rank on the test weights alone.
* Hold all scales fixed and give every original zero variable positive derivative. On each row touching either bound, choose its high derivative so that the row cost moves strictly inward, compensating the effects of zeros. The active upper and lower bounds never coincide.
* Cancel the centered-mean changes by strictly positive test weight derivatives. This is possible because the displacement vectors contain zero in the interior of their convex hull, so an arbitrary prescribed vector divided by a sufficiently large total weight lies in that interior and has a strictly positive representation. Restore total weight by proportional changes of the original masses, which do not alter centered means.

All active inequalities now move strictly inward. The usual finite-dimensional multiplier rule applies. Subtract the centered means with prices $\lambda_j$, and subtract each upper constraint with coefficient $p_i t_i^+$ and each lower constraint in its reversed orientation with coefficient $p_i t_i^-$, both $t_i^\pm\ge0$. Put $s_i=h+t_i^+-t_i^-$. Stationarity of the weights gives the price support on all test rows with equality on the original support. Averaging identifies its constant $V$. Scale differentiation of the means vanishes by balance, and derivatives of continued tests vanish due to zero weights. Thus
$$E[(r_j-1)^2-s_i\phi(r_j)]=0.$$
At positive coordinates the entry equation holds. At a zero the uncorrected chart derivative equals $p_i a_j s_i$, hence $s_i\le0$. Below the upper bound $s_i\le h$.

The spanning inequalities bound prices uniformly over every such finite extension, and the original high entries bound the $s_i$ through the entry equations. The remaining relations are closed in $(\lambda,s)$, with the cost signs imposed directly. The finite intersection property on this bounded closed set gives simultaneous support on the full shell. This argument does not require the maximizing weights to be unique. At fixed support and scales every decomposition of maximizing weights into vertices uses only maximizing vertices.

## Strict price bounds, including signed rows

A low coordinate $r<1$ can be replaced by its upper cost mate $R>1$ without changing the shell constraint. Since $R-1>1-r$ (compare the two costs at opposite deviations using their derivatives), every supported low forces $\lambda_j>0$. Each column has a low since gain is positive and its mean is one. With $s$ fixed the scalar low maximum
$$W(\lambda,s)=\max_{0\le u\le1}\{(u-1)^2-s\phi(u)-\lambda(u-1)\}$$
is at the unique low root for $s>0$ and at zero otherwise. For $s>0$, $\partial_\lambda W=1-U$ is strictly concave since its derivative $U/(s-2U)$ decreases as $\lambda$ increases. Since $W(0,s)\ge0$, integration over $[0,\lambda]$ gives $W(\lambda,s)>\lambda(1-U)/2$. For $s\le0$ use $W=1-s+\lambda$.

At any column, its expected priced expression is zero by balance and scale stationarity. Substitute the last strict lower bound on all lows and use balance again. For each high, substituting $\lambda=2(H-1)-s\log H$ into its priced expression plus $\lambda(H-1)/2$ gives $-s[(H+1)\log H/2-(H-1)]$. Thus the weighted sum of $s[(H+1)\log H/2-(H-1)]$ over highs is strictly positive. Its bracket is positive for $H>1$ by differentiation, hence some high has $s>0$ and $\lambda<2(H_j-1)$ even if a different high has negative multiplier. This step does not use a mean-multiplier identity for shell rows, which would generally be false.

## Shifted relaxation

Here use the [low3 notation](../low3/README.md) with $k$ one smaller than in the shell. The same shift $h$ must be kept fixed when comparing different numbers of columns in the strict-growth argument. For a fresh high $H$ use scale $a=1/\phi(H)$, put zero in the new column of old rows, multiply their old scales by $1-a$ and weights by $1-1/H$, and put ones in all old columns on the new row of weight $1/H$. The added gain is $a(H-1-h\log H)$, asymptotic to $1/\log H$ for fixed $h$. This dominates the dilution loss. Compactness uses weight reduction and dropping vanishing or diverging scales before invoking strict growth.

Only upper cost bounds are present here. Strictly feasible spanning tests exist about the unit vector and decreasing all scales makes original binding constraints move strictly inward. Thus $s_i\ge h$ and the mean of $s_i$ is $h+V$ by complementary slackness and summed scale equations. Here $V$ denotes expected shifted column gain **excluding** the initial $h$. For a binding all-low row of multiplier $s_0>h$, put $Q(s)=s-h-V+\sum a_jW(\lambda_j,s)$. At $s_0$, $Q=Q'=0$. A high at multiplier $s$ is binding by strict convexity in its high cost, and has $Q'(s)>0$ because $H>12$ for all large dimensions. Thus $s>s_0$. The minimum-price calculation in the cited relaxation then applies unchanged, since it differentiates away the additive constant in $Q$. At the minimum-price column it forces $\lambda\le s-2$ while for at least one of its highs $H+U-s\le P/P'\le\lambda$. In particular $s\ge(H+U+2)/2$ and $s(\log H-1)\le H-U-2$, impossible for $H>12$. Hence every row retained in the shifted count is a high row and the error mass below the shift is zero. This is exactly the regime of range 2, $\theta=.6$, in [the shifted comparison](../uniform/shifted.tex).

The replacement of every occurrence of 2 by $h$ would be incorrect in scalar derivatives of the quadratic term. Only the objective's cost baseline and the corresponding reference for the nonnegative constraint multiplier change.
