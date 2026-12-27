# Source review of the signed multiplier check

**Finding.** I found no blocking issue in [signed.cpp](extreme/signed.cpp), SHA-256 prefix **cd8d46a6bc9a**, under the negative-axis hypotheses in [the reduction](negative-axis.md). This review covers the source and analytic interface. I did not run the signed executable. I previously replayed the ordinary, central and small-price checks. The final coefficient choices in the signed checker supersede the exploratory choices at the end of the reduction.

## Domain and coefficients

For a positive partner of the negative axis, \(H\ge e\) and \(\lambda\ge e-2>.718\). Write \(X=H-u,\ A=H+u-s\), \(D=cX(A+j)\), with \(j=0\) for the ordinary price branch or \(j=5\) for the small-price branch. Only rows with \(f^2>1.03D\) change. When \(s\ge12\), \(f=s\) and \(D\ge cH(H-s)\). The change requires \(H<3.1s\), since \(1.03c(3.1)(2.1)>1\). For \(s\ge180\) the price is negative at \(H=3.1s\) and the positive-price high root lies farther right. Thus a change requires \(s<180,\ H<558\) in this range. For \(s<12,\ H\ge560\), \(D\ge c(559)(548)\) exceeds \(f^2\). The search from 2.718 to 560 covers all required highs.

The code's lower bound on \(h=2f_{\rm new}-s\) and upper bound on \(j_{\rm new}\) follow from
\[
 f_0=\min(f,.72s+.3),\quad f_{\rm new}=\max(f_0,\sqrt{1.03D}),\quad
 j_{\rm new}=\max\{j,f_0^2/(1.03cX)-A\}.
\]
In particular \(f_{\rm new}^2/[cX(A+j_{\rm new})]=1.03\) exactly. Both changed and unchanged rates are at least .13. This supplies the slope condition \(f^2/D\le.9+\alpha\) after updating the denominator. The repeated column must carry the positive row's chosen \(j\) on the negative axis as well.

## Interval checks

- The price upper endpoint is valid because a positive-price high lies on the increasing part of \(2(H-1)-s\log H\). If the left endpoint lies on the decreasing part, its price is nonpositive, so the floor remains valid. The two price branches both include 3. Five interval iterations of the low fixed-point map from \([0,1]\) enclose its root without requiring contraction.
- The directed square checks enclose the square root. The native multiplication by two in the lower bound on \(h\) is exact in this range. The earlier pruning step uses equality of the ordinary and small-price \(f\) functions only where \(s\ge8\).
- The loss \(W+j_{\rm new}(1-U)\) increases in price and in the shift and decreases in the partner multiplier. Consequently the table uses upper price and shift endpoints and the left partner endpoint. All three upper bounds used by the table are valid, including \((\lambda/2+j_{\rm new})\lambda/(t-2)\) for \(t>2\).
- The three pair modes cover a changed row against an unchanged ordinary row, an unchanged small-price row and another changed row. The interpolation correction is needed only for the ordinary partner. The knots include each change in rate and each branch boundary. The floor test skips the ordinary clipped slabs because the clipping formula itself enforces that floor.

## Beyond the finite grid

For a changed row and \(t\ge16384\), one has \(\lambda<1118\) and \(j_{\rm new}\lambda\le2 f_{\rm new}^2/(1.03c)\), since \(\lambda\le2(H-1)\) and \(X\ge H-1\). Thus
\[
 1.03[W+j_{\rm new}(1-U)]
 \le\frac{1.03(1118)^2/2+2(180)^2/c}{t-2}<64.
\]
The changed residual is at least \(-180-.18t-64\). The large partner gives at least \(.415t+d_*(B-s)\) by the existing infinite-tail bound. In the ordinary branch \(W\le\lambda+1\) still fits that bound because the infinite-tail test drops the full subtractive shift in the scaled price. In the small-price branch its loss is at most \(1.03(3+1+5)\). These estimates also give the required large-row floor at partner zero. The combined residual is strictly positive.
