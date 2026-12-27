# Independent review of the movable-origin argument

I reviewed [arc.md](../root/arc.md) at POSIX cksum 2875894171 and [arc.py](../root/arc.py) at 3638956041. One intermediate lower bound is false in that version. A small coefficient reduction repairs it without changing the theorem or its equality cases. I found no other mathematical gap in the specified argument.

## Counterexample and repair

In the low case $Y>0,c\ge0$, convexity and the endpoint bound give $f(c)\le.127e^2-.396 a j$. Indeed the secant estimate yields coefficient $.127/.32=.396875$ in the subtraction. The low loss contains $.14e^2(1-r)=.14e^2(1-l-Y)$. Thus the remaining coefficient of $e^2/a$ outside the $Y$ bracket can be bounded by
$$.14(1-l)-.127\ge.14(1-1/423)-.127>.0126.$$
The draft's $.013$ loses the $l$ term.

For a concrete counterexample take $k=423$, $e=.5$, $r=.013123$. Then $0<c<.000006$. The actual difference $[(U-F)/B-f(c)]/a$ lies near $.01665745420183$. The former displayed lower bound is near $.01666427611272$, more than $.000006$ larger. The [independent checker](arc-audit.py) verifies this failure using rational intervals. The actual difference remains positive, so this is a counterexample to the intermediate estimate only.

Replace $.013 e^2/a$ there by $.0126 e^2/a$. At $e>.65$ one retains
$$ .0126 e^2/(1+e)>.0126\cdot.65^2/1.65>.0032.$$
The bracket remains positive for $e\le.65$ as written. For $e>.65$ it is bounded below by $-.128L+.302t+.32$. The adversarial term after multiplication by $Y$ costs less than $.0013$. The repaired estimate therefore still supplies a strict inequality.

## Other details checked

* The positive normalization root is unique. The lower bound for $m$ uses monotonicity of $q_0/(C-b+bq_0)$ at $C=\log d$ and subtracts the full $.388n$ before substituting the smallest admissible $q_0$. Both likelihood centering and the scalar cost identity are exact after this shift.
* The high row is unique by the subset lower cost. The common-output term is strict away from one in the Jensen regime. The remaining cases follow by summing (3) and checking the two affine majorants of the convex residual cost at their endpoints. When $V\le1$ with no high, the $Z$ argument has slack even at the endpoint $k=423$.
* For $Y<0$ the three sign cases have positive remainders with the stated constants. For $Y>0,c<0$ the small and large analytic tails pass. In the compact boxes the lower bound on $M_0$ uses that $E/(E-1)$ decreases in $E$. Cross multiplication preserves signs since $Y>0$.
* In the high case below one, the upper cap on $s$ is the minimum of one increasing and one decreasing function. Using the separate upper bounds gives a containing interval in $s$. Concavity justifies checking both endpoints. Above one the continuous limit at one is safe in the first box because each normalized quadratic has its minimum below $1$.
* In the original code all transcendental arguments needing directed truncation are nonnegative. The exponential tail after degree 119 is smaller than the degree-119 term since the next-term ratios are at most $32/120$. The positive logarithm series has tail ratio bounded by $(7/9)^2$.
* Equality requires every informative coordinate at the two scalar contacts. Normalization then gives $\gamma C=D+nb=(k-1)L$, and coordinate means force identical total input weight on the $n$ high labels.

## Reproduction

From the square9 directory run

~~~sh
python3 -B root/arc.py
python3 -B counter/arc-audit.py
~~~

Both passed. The original subdivision verified 1,930 low cells, 610 below-one cells and 700 above-one cells with margins greater than $.0000120025$, $.0140055634$ and $.0028364377$. The independent implementation checked 77 endpoint or counterexample inequalities, then 1,976 low boxes and 18 and 37 high boxes on independently chosen subdivisions. It uses [audit.py](audit.py) and [pressure.py](pressure.py) for the elementary functions. It does not import the original checker. The tests cover the compact scalar inequalities and selected endpoint estimates. The reductions to those checks are written proofs.
