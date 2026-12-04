# The size of a compatible reserve for interior targets

Fix $X=2^e$, $u=\lceil X/(17e)\rceil$ and $w_k=p(k)+2$. The frozen local pool consists of the weights accepted in increasing index order from $[u,\min(512u,2X)]$, starting at index 13 and testing compatibility with the nine weights at indices 4 through 12 and all earlier acceptances. A reserve is a single family shared by every target in $[X,2X]$. All reserve weights must also be mutually nondividing and compatible with the local pool. A particular representation can use any subset. Extra weights count additions beyond the nine. [Previous rules and certificates](greedy-gaps.md)

## A conditional bound valid at arbitrarily large scales

Fix an integer $h\ge1$ and $0<\epsilon<1$. There are constants $C$ and $e_0$, depending only on $h,\epsilon$, with the following property. Take **any** antichain of partition weights from $[u,512u]$ at exponent $e\ge e_0$. Suppose its total $S$ is at least $(2+\epsilon)X$. Suppose a disjoint compatible reserve represents every integer in $[L,R]$, where
$$
L\le(1-\epsilon)X,\qquad R-L+1\ge C u/e^h .
$$
Their union represents every integer in $[X,2X]$. This applies to any thinning satisfying the mass hypothesis. In particular, the earlier requirement to bridge from zero to the first local weight can be reduced by any fixed power of $e$ for interior targets under these hypotheses. The order $h$ is fixed before $e$ tends to infinity. The statement supplies no uniform constants for increasing $h$.

**Density of the retained indices.** Write $c=\pi\sqrt{2/3}$. The first Rademacher term puts the full band inside an index interval of length at most $B e$ for an absolute $B$ and gives $n\asymp e^2$ throughout. Indeed, $\log w_n=c\sqrt n-\log n+O(1)$ with an exponentially accurate smooth model having derivative asymptotic to $c/(2\sqrt n)$. The retained pool has at least $S/(512u)\gg e$ indices. Write this lower bound as $\delta e$. [Johansson, equations (1.4)–(1.8)](https://doi.org/10.1112/S1461157012001088)

**Disjoint short progressions.** Fix an order $1\le r\le h$. For each fixed integer $M\ge1$ and all sufficiently large $e$, any remaining set of at least $\delta e/2$ band indices contains a $2^r$-term arithmetic progression whose common difference is between $M$ and $K_rM$. Here $K_r$ depends on $r,B,\delta$ and is independent of $M$. On each residue class modulo $M$, partition the index positions into consecutive groups of $K_r$ positions in that class. At most $M K_r$ positions belong to incomplete groups. For large $e$ some complete group has density at least $\delta/(4B)$. Take $K_r$ from the finite density form of Szemerédi's theorem for this density and length $2^r$. An arithmetic progression inside that group, returned to its original indices, has the required step. [Szemerédi, Acta Arithmetica 27 (1975), 199–245](https://doi.org/10.4064/aa-27-1-199-245)

Choose a constant $\gamma>0$ so small that using $\lfloor\gamma e\rfloor$ disjoint progressions at each order consumes at most $\delta e/2$ indices and at most $\epsilon X/2$ total weight. This is possible since there are at most $\gamma e\sum_{r=1}^h2^r$ used indices, each at most $512u$, and $eu/X\to1/17$. The preceding argument can then extract all these progressions one at a time. The fixed step lower bound $M_r$ at each order will be chosen below.

**Two choices from a progression.** On the progression starting at $n$ with step $d$, use the coefficients of
$$
\prod_{j=0}^{r-1}(E^{2^j d}-1)
$$
where $E$ is the index shift. Binary expansion assigns a coefficient $+1$ or $-1$ to each of the $2^r$ locations, with equally many of each. Taking all positive or all negative locations gives two subset sums with positive difference $g$. For constants $a_r,b_r>0$ independent of the chosen fixed $M_r$ and for all sufficiently large $e$ (the threshold can depend on $M_r$),
$$
a_r M_r^r u/e^r \le g \le b_r (K_r M_r)^r u/e^r .
$$
To verify this, let $G(t)$ be the smooth growing first Rademacher term. Uniformly across the band $w_n=G(n)(1+O(\exp(-a e)))$ for some $a>0$. For fixed $r$, differentiation of the explicit first term gives $G^{(r)}(t)\asymp_r u/e^r$ with positive leading term $G(t)(c/(2\sqrt{t}))^r$. Integrating this derivative over the $r$ shifts gives the displayed bounds since their product is $2^{r(r-1)/2}d^r$. Replacing the smooth values by the exact integers costs $O_r(u\exp(-ae))$. Of the two alternatives, denote the smaller sum by $b$ and the larger by $b+g$. [First-term and difference calculation](near-target-sums.md)

**Joining the intervals.** If a current interval has length at least $g$, translating by the two alternatives gives a new interval with its lower endpoint increased by $b$ and its length increased by $g$. This elementary step has a Lean proof. Disjointness of the progressions allows one independent choice on each. [PrimitiveExtension.lean](PrimitiveExtension.lean)

Select $M_1$ large enough that $(\gamma/2)a_1 M_1\ge512$. Next, in ascending order of $r$, choose $M_r$ so that
$$
(\gamma/2)a_r M_r^r \ge b_{r-1}(K_{r-1}M_{r-1})^{r-1}\quad(2\le r\le h).
$$
Take $C=b_h(K_h M_h)^h$. Now **use** the progressions in descending order, from $h$ to 1. The initial interval can absorb every order-$h$ gain. There are at least $\gamma e/2$ gains at each order, so after processing order $r$ the accumulated length suffices for each gain at order $r-1$. After order 1 the length is at least $512u$. Every remaining local weight can now be adjoined in full by the usual interval overlap inequality.

The final left endpoint is at most $L+\epsilon X/2\le X$. For the right endpoint, the unused local weights have total at least $S-\epsilon X/2>2X$ and each extends the right endpoint by its full value. This proves the claimed conditional coverage, including both endpoints.

For the actual frozen rule, two arithmetic inputs remain open here: a uniform mass surplus after screening by the nine fixed divisors, and a compatible initial block of the stated size and position at all sufficiently large exponents. Even $u/e^h$ grows exponentially in $e$ for each fixed $h$. Using all raw weights when estimating the mass of the screened pool would discard one of these hypotheses.

## Two consequences without a reserve hypothesis

**One antichain approximates every target in the dyadic interval.** Start with the whole band and discard the upper endpoint of every internal dividing pair. For fixed band ratio 512 this costs $O(1)$ weights per band, by the inverse-function estimate below with bounded quotients. The full-band weight density is $(3/\pi^2)(\log u)\,dt/t$ to leading order in the normalized coordinate $t=w/u$. Thus its retained total divided by $X$ tends to $511(3/\pi^2)\log(2)/17>6$. The discarded mass is $O(u)=o(X)$. Apply the proof above with a formal initial interval $[0,\lceil Cu/e^h\rceil-1]$. Its addition to the local subset sums covers $[X,2X]$. Subtract the initial shift: for every $T$ in that interval, some actual subset sum $s$ of this **same** antichain satisfies $0\le T-s<\lceil Cu/e^h\rceil$. The artificial shift supplies a bound on the error. An exact representation requires an actual compatible correction at that shift. The screened nine-weight construction can have a different local pool. [Density and band estimates](large-summands.md)

**Every frozen local pool leaves many compatible weights at intermediate sizes.** Fix $0<\alpha<1$. In the band $[u/e^\alpha,2u/e^\alpha]$, all but $O_\alpha(e^\alpha\log e)=o(e)$ of the partition weights can be kept together in an antichain compatible with the entire frozen local pool. The estimate holds even if all upper weights in $[u,512u]$ have to be avoided. For any fixed index progression there are $\gg e$ weights of that progression in the smaller band, and the same deletion budget applies.

Here are details of the bound. Write $I$ for the eventual inverse of the smooth model for $\log w_n$. Its explicit first term gives $I'(y)\sim 3y/\pi^2$ and $I''(y)\to3/\pi^2$. On the relevant bands $y\asymp e$, and $I(\log w_n)=n+O(\exp(-c'e))$ for some $c'>0$. For a pair $w_j=q w_i$ from the smaller to the larger band, the integer $2\le q\le512e^\alpha$. The lag $j-i$ differs from $I(y+\log q)-I(y)$ by exponentially little with $y=\log w_i$. Its model has derivative between fixed positive multiples of $\log q$, uniformly in these quotients. The smaller band has log-width $\log 2$, so only $O(1+\log q)$ integer lags can occur. Distinct smaller indices have log-weights spaced by $\gg1/e$. Hence their modeled lags for the same $q$ are separated by $\gg(\log q)/e$, and each integer lag occurs at most once. Sum over $q$ and delete all affected smaller indices. Inside the smaller band its only possible integer quotient is 2, costing $O(1)$ more deletions by the same argument. Finally, its index interval has length asymptotic to $(3\log 2/\pi^2)\log u$, yielding the progression count. [Related inverse-function estimate](near-target-sums.md)

The original six weights $7,13,17,44,58,79$ have prime factors $7,13,17,11,29,79$, respectively. On a fixed Ahlgren–Ono progression $p(n)$ vanishes modulo the product of those primes, so the surviving smaller weights on that progression avoid all six divisors as well. Their total is $\gg_\alpha u e^{1-\alpha}$. This leaves both compatibility with $9,24,32$ and a bound on consecutive sums to prove. Large total weight alone provides no such interval. [Ahlgren and Ono, Theorem 3 and its composite-modulus extension](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

## Exact finite certificates

For each row below take every subset of the first 20 local weights and sort the $2^{20}$ sums, including multiplicities. Start at the first sum at least the floor of one quarter of the total, and end at its complementary sum. If a smaller reserve covers as many consecutive integers as the maximum spacing in this central portion, the translated reserve intervals cover one consecutive block. Check that every remaining local weight fits the current length, updating the right endpoint after each one. Here the extra weights are increasing eligible prefixes as in the earlier six-weight test. These are sufficient counts.

| $e$ | Maximum spacing between central sums | Extra weights covering all of $[2^e,2^{e+1}]$ | Earlier sufficient count |
|---:|---:|---:|---:|
| 37 | 1192619 | 21 | 43 |
| 55 | 54039182285 | 67 | 106 |
| 56 | 188320796752 | 74 | 113 |
| 75 | 26072532406862398 | 157 | |

## A lower and upper bound at exponent 1024

Let $b_*$ be the minimum number of extra weights below $u$, at indices at least 13, needed by a **single** reserve for the entire interval, with the local pool and the nine original weights frozen. Then **$226\le b_*\le1022$**. The band contains indices 77309 through 78670 and the local rule retains 847.

For the lower bound consider just $[X,65X/64]$, containing $X/64+1$ targets. For each local weight $v$ put $c(v)=\lfloor 65536v/X\rfloor$. Every usable local subset has total rounded cost at most 66560, because all remaining summands are positive. Let $Q$ be the sum of the coefficients through degree 66560 of $\prod_v(1+z^{c(v)})$. This counts possible local supports with a downward rounding relaxation. The nine reserved weights have 228 distinct shifts. With $b$ further weights at most $228 Q\,2^b$ target values are attainable in the test interval. Exact coefficient arithmetic gives
$$
228Q\,2^{225}<X/64+1\le228Q\,2^{226}.
$$
This also allows arbitrary choices for the extra weights before the target is specified. The bound concerns the size of the shared family. The conjecture allows each target its own representation.

For the constructive upper bound, greedily take eligible indices 13 through 50 and certify a central interval from these and the nine reserved weights. Thereafter always add the largest unused compatible weight below $u$ that fits the current interval length, extending by overlap. Smaller skipped candidates remain available on later passes. After 1022 extra weights the interval is long enough to adjoin every frozen local weight by overlap. The verifier checks every pair for nondivisibility, both final endpoints and the lower-bound calculation. It cross-checks the partition values from FLINT against Euler's recurrence.

From this directory run the following. Only the elementary exchange lemma was checked in Lean. The finite certificates use exact Python integers and python-flint.

~~~sh
python check_interior_sums.py
python check_reserve_size.py
lean PrimitiveExtension.lean
~~~
