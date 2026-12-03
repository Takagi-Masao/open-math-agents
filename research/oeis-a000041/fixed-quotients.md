# How often can two shifted partition numbers have a fixed ratio?

Write $w_n=p(n)+2$ for $n\ge1$. The positive-index weights are strictly increasing. For fixed $q>1$, consider the solutions $i<j$ of $w_j=q w_i$. The argument below is on paper. The finite certificate and the two elementary divisibility implications have separate executable checks.

**Counting result.** The number of such pairs with $i\le N$ is $O_q(1+\log\log(3N))$. This holds even for a fixed real $q>1$. On each fixed compact range of quotients inside $(1,\infty)$ there is a finite $B>0$ for which the same bounds hold for the near equalities $|w_j/w_i-q|\le i^{-B}$. More precisely, the number with $N\le i\le2N$ is $O_q(1)$, with no upper cutoff on $j$. Both bounds are uniform when $q$ belongs to a fixed compact subinterval of $(1,\infty)$.

The consequence for divisibility is that all but $O_R(1+\log\log(3N))$ of the integer scale windows $[e^m,R e^m]$, $m\ge1$, $e^m\le w_N$, contain a genuine antichain of **all** partition weights lying in the window. The constant depends on the fixed $R>1$. The same conclusion holds for bounded rational ratios in any fixed finite list, by summation. This refines the earlier bound of $O_R(1)$ dividing pairs *per window* by bounding the total number of windows with any pair. [Earlier band argument](antichain-extension.md)

## An analytic curve for a fixed ratio

Put $c=\pi\sqrt{2/3}$ and
$$
 F(x)=c\sqrt{x-1/24}-\log(4\sqrt3(x-1/24))
       +\log\!\left(1-\frac1{c\sqrt{x-1/24}}\right).
$$
The first term of the Hardy–Ramanujan–Rademacher series gives $\log w_i=F(i)+O(e^{-a\sqrt i})$ for some $a>0$. For example, keep two series terms and apply the truncation bound at two. The second term, truncation error, decaying exponential of the first term, and the shift by 2 are all exponentially small relative to the displayed leading exponential. [Johansson, equations (1.4)–(1.8)](https://arxiv.org/abs/1205.5991)

Let $r=\log q$. For an exact pair put $t=\sqrt{i-1/24}$ and $h=j-i$. The estimate $F(x)\sim c\sqrt x$ gives $j\asymp i$, then $j/i\to1$. Using $F'(x)\sim c/(2\sqrt x)$ and the mean value theorem gives $h/t\to z_0=2r/c$. All these estimates are uniform on the specified compact sets of $q$.

For a real variable $z$ in a neighborhood of $z_0$, put $s=1/t$. The difference $F(i+tz)-F(i)$ is exactly
$$
 \Phi(s,z)=\frac{cz}{1+\sqrt{1+sz}}-\log(1+sz)
 +\log\!\left(1-\frac{s}{c\sqrt{1+sz}}\right)-\log(1-s/c).
$$
This is analytic near $(0,z_0)$ and $\partial_z\Phi(0,z_0)=c/2$. Thus the smooth model equation $\Phi(s,z)=r$ has an analytic solution $z=z(s)$ with $z(0)=z_0$. For an exact discrete pair, $h/t$ differs from $z(1/t)$ by $O(e^{-a't})$ because $\partial_z\Phi$ is bounded away from zero. The model has $1/h=s/z(s)$, whose derivative at zero is $1/z_0>0$. Invert this analytic map near zero to express $s$ in terms of $1/h$. Consequently there is a meromorphic germ at zero defining a real function $f(h)=s(1/h)^{-2}+1/24$, where $s(\cdot)$ here denotes the inverse. Its Laurent expansion has a pole of order two and begins $f(h)=h^2/z_0^2+O(h)$.

For exact pairs,
$$
 |i-f(h)|=O_q(e^{-a_q h}).
$$
Indeed the modeled and true values of $h$ differ by at most $O(t e^{-a't})$, and $f'(h)=O(h)$. Polynomial factors can be absorbed by decreasing the exponential rate. Analyticity and the implicit inversions hold uniformly on compact sets of $r>0$. In particular $f(h)=P(h)+O(1/h)$ and $f^{(3)}(h)=O(h^{-4})$ for a quadratic polynomial $P$, by termwise differentiation of its convergent Laurent series.

## Transcendence of the model curve

For every algebraic germ $P$ that could coincide with $f$ near positive infinity, the function
$$
 E_P(h)=F(P(h)+h)-F(P(h))-r
$$
cannot vanish identically near $h=+\infty$. Here an algebraic germ is a branch of a function satisfying a polynomial equation over $\mathbb C(h)$.

To see this, suppose the identity held and put $u=\sqrt{P(h)-1/24}$, $v=\sqrt{P(h)+h-1/24}$, taking the positive branches for large real $h$. Exponentiating would give the algebraic identity of germs
$$
 e^{c(v-u)}=q\,\frac{v^2}{u^2}\,
                  \frac{1-1/(cu)}{1-1/(cv)} .
$$
The right side is meromorphic on the compact connected Riemann surface of this pair of algebraic branches. A nonconstant meromorphic function $v-u$ on that surface must have a pole. Its exponential has an essential singularity there, contradicting the meromorphic right side by analytic continuation. Thus $v-u=\delta$ is constant, necessarily positive. Now $h=(v-u)(v+u)$ forces $u=(h-\delta^2)/(2\delta)$. The rational factor on the right would have to be constant, hence equal to its limit 1. As a rational function of $u$ it is
$$
 \frac{(u+\delta)^3(cu-1)}{u^3(cu+c\delta-1)}
    =1+\frac{2\delta}{u}+O(u^{-2}).
$$
This contradiction works even when the quadratic coefficient happens to be rational. It requires no irrationality claim about $(\log q)/\pi$.

## Sixteen columns suffice on an entire interval from \(H\) to \(H^2\)

Take the sixteen monomials $h^\alpha i^\beta$ with $\alpha,\beta\ge0$ and $\alpha+2\beta\le6$. There are $7+5+3+1=16$. For each $H\le h\le H^2$, evaluate them at the integer pair $(h,i)$. **Every determinant of sixteen such rows vanishes for sufficiently large $H$.**

First use $f(h)$ in place of $i$. Each column is a convergent Laurent series in $1/h$, with largest possible power $h^6$. Truncate each at $h^{-200}$. All entries are $O(H^{12})$ and each tail is $O(H^{-201})$, giving total determinant error $O(H^{-21})$ by expansion one column at a time. Each truncated column is a finite linear combination of vectors $(h_\nu^k)_\nu$ with $-200\le k\le6$. Terms using the same exponent twice give zero. For the remaining sixteen distinct exponents, a nonnegative power $h^k$ costs at most $H^{2k}$ and a negative power costs at most $H^k$. The largest possible sum of these cost exponents occurs for $k=6,5,\ldots,-9$ and equals
$$
 2(1+2+\cdots+6)-(1+2+\cdots+9)=42-45=-3.
$$
Multilinearity gives $O_q(H^{-3})$ for the model determinant, uniformly in the nodes. Replacing $f(h)$ by the exact $i$ costs $O_q(H^{O(1)}e^{-a_qH})$. The resulting determinant is an integer of absolute value less than one. The Laurent coefficients, tails and approximation errors all have uniform bounds on a compact range of $q$.

The matrix of all these rows therefore has rank at most fifteen, including when it has fewer than sixteen rows. There is a nonzero polynomial $P_H(h,i)$ supported on the sixteen monomials that vanishes at **every** exact point in this interval. Normalize its largest coefficient to have absolute value one. Its coefficients can depend on $H$ and $q$.

## Bounding the number of near zeros

Suppose there were intervals with $H\to\infty$ and unboundedly many exact points. After passing to a subsequence, the normalized coefficients of $P_H$ tend to those of a nonzero polynomial $P_*$, and $q$ tends to some $q_*>1$ in the compact range. Put $s=1/h$ and consider
$$
 g_H(s)=s^6P_H(1/s,f_q(1/s)).
$$
The pole order bound gives analyticity on a fixed disk about zero, including at zero. On a smaller disk these functions converge uniformly to $g_*(s)=s^6P_*(1/s,f_{q_*}(1/s))$, by the analytic dependence established above. The limit is not identically zero by transcendence. Choose a disk centered at zero on whose closure the only possible zero of $g_*$ is its center. On the boundary the limit is bounded away from zero. By Rouché's theorem the number of zeros of $g_H$ inside is eventually the multiplicity $k$ at zero of $g_*$.

At each exact grid point $s=1/h$ one has $|g_H(s)|\le H^{O(1)}e^{-aH}$ since $P_H(h,i)=0$. If $k=0$, the minimum modulus principle rules this out. Otherwise divide $g_H$ by the monic product of the $k$ linear factors from its zeros in the disk. That product is uniformly bounded above on the circle. The remaining holomorphic zero-free factor is uniformly bounded away from zero there and hence throughout the disk. Each exact grid point must therefore lie within $O((H^{O(1)}e^{-aH})^{1/k})$ of one of the $k$ roots. This distance is $o(H^{-4})$. Distinct integer lags between $H$ and $H^2$ have reciprocals separated by at least $H^{-4}$. Also each lag gives at most one integer $i$, by the exponentially small approximation to $f_q(h)$. Thus there are at most $k$ exact pairs on the subsequence, a contradiction.

We have proved **$O_q(1)$ pairs on each lag interval $[H,H^2]$**. For $i\le N$ the lags are $O_q(\sqrt N)$, and repeated squaring from a fixed starting point covers them with $O(1+\log\log(3N))$ intervals. For $N\le i\le2N$ all lags fit in one such interval for large $N$. This proves the counting result, including compact uniformity.

## A polynomial tolerance in the ratio

Fix a compact quotient range $I\subset(1,\infty)$. For $q\in I$ and polynomials $P$ with the same sixteen monomials and maximum coefficient modulus one, the germs $s^6P(1/s,f_q(1/s))$ have a **uniform finite upper bound $K$ on the order of vanishing at zero**. Otherwise compactness of the parameters gives a limiting normalized polynomial and quotient for which every Taylor coefficient vanishes, by continuity of those coefficients. Transcendence rules this out.

Suppose $|w_j/w_i-q|\le i^{-B}$. The logarithmic error is $O_I(i^{-B})$ because $q$ stays bounded away from zero. The implicit-curve argument now gives $|i-f_q(h)|=O_I(h^{2-2B})$ for fixed $B$ at large $h$, absorbing the exponential Rademacher error. Indeed the error in $h/t$ is $O_I(t^{-2B})$, and converting to $i$ costs two powers of $t\asymp_I h$. For $H\le h\le H^2$ an entry $h^\alpha i^\beta$ differs from its model by $O_I(h^{6-2B})=O_I(H^{6-2B})$ if $B>3$. Expansion of the sixteen-column determinant gives total replacement error $O_I(H^{186-2B})$. Take $B>\max(94,2K)$. The integer determinant still vanishes for large $H$, and the normalized function $g_H(1/h)$ at a candidate pair has magnitude $O_I(H^{-2B})$. The same disk argument puts $1/h$ within $O(H^{-2B/k})=o(H^{-4})$ of one of $k\le K$ roots on each limiting subsequence, with the zero-free case handled by the minimum modulus principle. There is again at most one $i$ per lag. This proves the claimed bound for near equalities. This proof gives existence of a sufficient exponent; it does not evaluate the zero-order bound $K$.

## What this gives for sums

Fix $R>1$. Any dividing pair inside $[e^m,R e^m]$ has an integer quotient between 2 and $\lfloor R\rfloor$. Each pair occurs in at most $1+\lceil\log R\rceil$ integer choices of $m$. If $e^m\le w_N$, its lower index is $O_R(N)$ by the first-term estimate. Summing the counting result proves the bound on exceptional windows. The same argument gives only $O_R(1)$ exceptional integer windows with $m\in[L,2L]$ as $L\to\infty$. In fact the lag is comparable to $m$ for each fixed integer quotient, so even $L\le m\le L^2$ requires only a bounded number of squaring intervals.

There is also a single set of indices on which every fixed quotient eventually disappears. More precisely, for any nondecreasing $g(N)\to\infty$ one can discard $O(g(N)(1+\log\log(3N)))$ indices through $N$ and leave only finitely many pairs of each fixed integer quotient. For $m=2,3,\ldots$, bound the count of upper endpoints of pairs with $q\le m$ through $N$ by $C_m(1+\log\log(3N))$, taking $C_m$ increasing. Choose increasing thresholds $N_m$ with $g(N_m)\ge C_m$. Discard an upper endpoint $j$ if it has quotient $q$ and $j\ge N_q$. At $N_m\le N<N_{m+1}$ the discarded indices are included in the count up to quotient $m$. A surviving pair of quotient $q$ must have $j<N_q$. A pair whose quotient grows with its indices can survive this deletion.

To connect the windows to actual consecutive sums, start with the 824 weights of the previous certificate. Remove $9,24,32$, the only weights in that family supported on primes 2 and 3. For each retained $v$, let $v'$ be the cofactor after removing all factors of 2 and 3, and take $M=\operatorname{lcm}_v v'$. The verifier checks that $M$ is coprime to 6, has 63121 bits, and shares a factor greater than one with every retained weight. For every $n$ in a fixed index progression, Ahlgren and Ono give $p(n)\equiv0\bmod M$. For all sufficiently large such $n$, $w_n$ is incomparable with every retained $v$, since $w_n\equiv2\bmod v'$ and $v'>1$ is coprime to 6. The reverse divisibility is excluded by size. The progression and its threshold are existential. [Ahlgren and Ono, Theorem 3 and the subsequent composite-modulus assertion](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

The retained family of 821 weights covers the following closed intervals, even after any specified number of additional erasures up to the indicated budget.

| Additional erasures | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| 0 | 5298 | 6527824500687013331344282147924628518220 |
| 1 | 37366 | 6190836435293565709829707173044852818846 |
| 2 | 245243 | 5864758967845885487656387788233645192244 |
| 3 | 3093035 | 5569358793720888464658338398468430407247 |
| 4 | 26548960 | 5283535403050294118156115590239303302171 |
| 5 | 64117659 | 5006981391644662643985877320990396855377 |

In each sufficiently large nonexceptional window, take **any subset** of the progression weights in the window and let its sum be $S$. Then every integer in $S$ plus the corresponding table interval has an exact antichain representation, using all selected large weights and only surviving small weights. For progression step $D$, there are $(3\log R/(\pi^2D)+o(1))m$ progression weights in the window by inversion of $F$ (its inverse derivative at $y$ is asymptotic to $3y/\pi^2$). Thus the set of choices grows with the scale. Different choices may have equal sums, and the intervals need not overlap between widely separated scales.

Run `python check_centers.py` to recompute the finite intervals for all deletion budgets from zero to five and enumerate the nine exact pairs with $2\le q\le100$ and $1\le i<j\le100000$. The run gives no explicit starting threshold for the analytic estimates. Lean checks the elementary band and congruence implications. The count does not bound arbitrarily growing quotients and does not establish coverage of every prescribed integer. [Numerical check](check_centers.py) · [Lean lemmas](PrimitiveExtension.lean)
