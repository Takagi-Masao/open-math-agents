# A partition-weight band protected by Ramanujan's congruence

Write $w_k=p(k)+2$ and $X=2^e$. Replace the earlier nine-divisor filter by the single family
$$
 A=\lceil64 X/e\rceil,\qquad
 P_e=\{w_k:A\le w_k<2A,\quad k\equiv4\pmod5\}.
$$
This change of selection rule is important. The estimates below concern $P_e$. Every member is $2\bmod5$ by Ramanujan's congruence, and two distinct members have ratio strictly below two. Thus $P_e$ is an antichain, and **every** lower weight divisible by 5 and below $A$ is compatible with **every** member. The lower weights used together must themselves form an antichain. [Ahlgren and Ono, §1, Ramanujan's congruences](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

## An unconditional supply of large weights at every scale

Set $H=\log A$, with natural logarithms. The first Rademacher term gives the index density $(3/\pi^2+o(1))H\,dt/t$ on $t=w_k/A\in[1,2]$. Indeed the smooth inverse of the log-weight has derivative asymptotic to $3H/\pi^2$, and the exact log-weight error is exponentially small in $H$. On each fixed subinterval the progression takes one index in five up to endpoint rounding. Integrating $t$ by Riemann sums and using $H/e\to\log2$ gives
$$
\frac{1}{X}\sum_{v\in P_e}v\longrightarrow\frac{192\log2}{5\pi^2}>2.69 .
$$
This mass exceeds the upper endpoint $2X$ by a fixed fraction of $X$. The estimate holds for every sufficiently large exponent. [Johansson, equations (1.4)–(1.8)](https://arxiv.org/abs/1205.5991)

## A shared family approximating every target in its own residue

Put $m=\lceil A\exp(-(\log H)^2/200)\rceil$. For every sufficiently large $e$ and every integer $T\in[X,2X]$, some subset of $P_e$ has sum $s\le T$ with $s\equiv T\bmod5$ and $T-s\le5(m-1)$. The same $P_e$ serves every target at that scale. More generally, **exact coverage** follows if mutually nondividing lower weights divisible by 5 and below $A$, after division by 5, have subset sums covering $[L,L+m-1]$ for an integer $0\le5L\le X/2$.

Here are the details for the growing order of differences and for the endpoints. Start with the arithmetic progression of available correction sums $5L,5(L+1),\ldots,5(L+m-1)$. To prove the approximation assertion, use $L=0$ with these as formal shifts and subtract the shift at the end.

1. At the first progression index of the upper band use the disjoint blocks of the fixed-progression difference construction, with $D=5$, $r=\lfloor\log H/100\rfloor$, and dyadic strides $s\le H^{0.6}$. At each order $h=r,\ldots,1$ and stride $s$ take $4\cdot2^r$ blocks. The two alternatives are the positive and negative terms of $\prod_{i=0}^{h-1}(E^{5\,2^i s}-1)$. Both sides have $2^{h-1}$ weights, so their gain $g$ is divisible by five. The entire array spans $O(4^r H^{0.6})=o(H)$ indices and fits at the start of the band, whose length in indices is asymptotic to a positive constant times $H$. All of its weights are $(1+o(1))A$.

2. Uniformly in these blocks, writing $\lambda=\pi\sqrt{2/3}/(2\sqrt n)\asymp1/H$ at the initial index $n$, the gain is positive and asymptotic to
$$
a_{h,s}=A(5\lambda)^h 2^{h(h-1)/2}s^h .
$$
The growing first Rademacher term $G$ satisfies $G^{(h)}(t)=(1+o(1))A\lambda^h$ uniformly on the array. One obtains this by Cauchy's coefficient formula on circles of radius $h/\lambda$. The relative error in approximating $G(t+z)/G(t)$ by $\exp(\lambda z)$ is $O((\log H)^2/H)$ on these circles, with coefficient loss $O(\sqrt h)$. Integrating over the $h$ shifts yields the gain estimate. The exponentially small relative errors in the partition values remain negligible after the $2^h$ additions. [Detailed derivative and gain estimates](near-target-sums.md)

3. A lattice interval of $N$ positions in one residue class extends by $g/5$ positions if the two alternatives have gain $g\le5N$. Its lower endpoint shifts by the smaller alternative. Use increasing strides within each order. Initially $g_{r,1}\le5m$ since $\log(a_{r,1}/A)=(-1/100+(\log 2)/20000)(\log H)^2+O(\log H)$. At a doubled stride the leading gain increases by $2^h$, and the $4\cdot2^r$ copies at the preceding stride suffice. At a transition from order $h\ge2$ to $h-1$, the ratio $a_{h,s_{\max}}/a_{h-1,1}=5\lambda\,2^{h-1}s_{\max}^h$ tends uniformly to infinity. Thus every overlap holds. The span after the last first-order stride is at least $c_1 A H^{-0.4}$ for an absolute $c_1>0$.

4. From the next $2t$ progression positions, pair the first $t$ with the last $t$ in order, where $t=\lceil K\sqrt H\rceil$ and $K$ is a fixed constant. Each difference is $(1+o(1))5\lambda t A=O_K(A/\sqrt H)$, a positive multiple of five. Each can therefore extend the current interval. Since $\lambda H\to\pi^2/3$, their total gain is $(5\pi^2 K^2/3+o(1))A$. Take $K=2$. The resulting span exceeds $10A$.

5. Reserve four further weights as switches. Partition the other unused weights into groups of five, setting aside at most four leftovers. Taking either the whole group or none extends the lattice interval, as its sum is zero modulo five and below $10A$. The weights spent on the difference arrays and pairs total $o(HA)=o(X)$, and the switches and leftovers cost $O(A)=o(X)$. The groups consequently add more than $2X$ in total for all large $e$. The lower endpoint after the exchanges is at most $5L+o(X)$. Finally, zero through four switches in fixed prefix order shift the residue by $0,2,4,1,3\bmod5$ and raise the lower endpoint by at most $8A=o(X)$. All five translated lattice intervals start below $X$ and end above $2X$. Their union covers every target in the dyadic interval.

The exact-coverage implication still requires a lower interval of growing length. Counting the large weights or producing a few consecutive normalized lower sums does not supply that interval.

## How many shared correction weights are necessary?

The same progression count gives $|P_e|=(\beta+o(1))e$ with $\beta=3(\log 2)^2/(5\pi^2)=0.02920804\ldots$. A common reserve of $b$ weights gives at most $2^{b+|P_e|}$ subsets. Covering $[X,2X]$ requires $X+1$ distinct sums. Consequently $b\ge(1-\beta-o(1))e$ for any such reserve, even if it may use unrestricted smaller weights. The count is for one shared family. The number of weights in an individual representation can be smaller. At $e=4096$, the exact upper count 120 gives $b\ge3977$, since $2^{4096}<X+1$. The construction below uses 4,885.

## Exact computation through a 1,234-digit bound

At $e=4096$, $P_e$ has 120 weights. A separate finite construction supplies a compatible reserve. In increasing order take the weights from indices 4 through 1000 that are nonzero modulo five and comparable with neither any earlier selection nor any upper weight. These 831 weights give a central interval starting at 69,818 by exact subset sums on a small prefix and interval overlaps for the rest. Then take the largest eligible unused weight below $A$ that is divisible by 5 and no greater than the current interval length. Check compatibility with the seed and all previous additions. After 4,054 additions every upper weight fits by overlap.

The resulting 5,005 mutually nondividing weights cover $[69818,U]$ with $\lfloor1000U/2^{4096}\rfloor=2742$. The largest index of a lower addition is 1,235,281. The earlier contiguous certificate reaches past 69,818, so together they represent **all integers $3\le n\le2^{4097}$ except 6**. The seed for this calculation includes weights nonzero modulo 5, checked directly against the finite upper family. This finite construction and the normalized-lower-weight sufficient condition above are distinct arguments. [Earlier certificate and replay](check_joined_interval.py)

The verifier recomputes exact partition values with FLINT. It checks all pairs for nondivisibility, every overlap, and the endpoint bounds. A second partition calculation inverts Euler's pentagonal polynomial modulo 5 and 65,537 and compares the coefficients at every selected index. The earlier certificate has its own independent recurrence check. These finite results are outside Lean. The all-scale existence of a sufficiently long exact lower interval and the separate perfect-power conjecture remain open.

~~~sh
python check_congruence_band.py
python check_joined_interval.py
~~~
