# Exact partition sums after excluding a growing range of divisibility quotients

Write $w_n=p(n)+2$ for $n\ge1$. Fix $0<\eta<1/3$. Discard each index $j$ for which some $i<j$ and some integer $2\le q\le j^\eta$ satisfy $w_j=q w_i$. **Every sufficiently large integer is a sum of distinct surviving weights**, even after any further fixed finite deletion. In fact, for every fixed $d>0$, the number of such representations of $T$, divided by $T^d$, tends to infinity.

This paper argument combines Steve Fan's strong-completeness theorem, Euler's pentagonal recurrence and a four-point determinant estimate. The cutoff uses the upper **index** $j$. Dividing pairs of larger quotient can still occur among the summands. The argument gives an existential starting target. [Fan, Theorem 1.1, v7](https://arxiv.org/pdf/2607.14071v7) · [Earlier fixed-quotient estimate](fixed-quotients.md)

## Euler's recurrence after sparse deletions

More generally, let $E$ be any set of deleted positive indices with $|E\cap[1,N]|=O(N^{1/2-\epsilon})$ for some $0<\epsilon<1/2$, and put $A=\{w_n:n\notin E,\ n\ge1\}$. Fan's theorem needs two facts about $A$.

**There are arbitrarily many surviving weights in every sufficiently large dyadic interval.** Put $c=\pi\sqrt{2/3}$. Near index $N$, the logarithm of the weight has an exponentially accurate smooth approximation with derivative asymptotic to $c/(2\sqrt N)$, given explicitly below. If $N$ is the first index with $w_N>Y$, monotonicity and this estimate put $(2\log 2/c+o(1))\sqrt N$ indices in $(Y,2Y]$. The largest of them is $N+O(\sqrt N)$. The deletion count through that index is $o(\sqrt N)$.

**For every real $\theta\notin\mathbb Z$, $\sum_{a\in A}\|a\theta\|=\infty$.** Here $\|x\|$ is distance to the nearest integer. Let $g_k=k(3k+1)/2$. For $N=g_k$, Euler's recurrence has one term $p(0)=1$, with sign $(-1)^k$. Let $G$ consist of zero and the positive generalized pentagonal numbers. All remaining terms have positive indices
$$
 B_k=\{g_k-g:\ g\in G,\ g<g_k\}.
$$
The signs $\sigma_g$ are $+1$ at zero and $(-1)^m$ at $g=m(3m\pm1)/2$ for $m\ge1$. Their sum through $g_k$ is $1+2\sum_{m=1}^k(-1)^m=(-1)^k$. Removing the term at $g_k$ leaves total sign zero. Euler's recurrence therefore gives the exact identity
$$
 \sum_{g<g_k}\sigma_g w_{g_k-g}=(-1)^{k+1},
$$
where the sum runs over the indicated offsets. The equal numbers of positive and negative signs cancel the shift by two. For example $w_8+w_{10}+w_{15}=246$ and $w_3+w_{13}+w_{14}=245$. [Euler's recurrence and partition references](https://oeis.org/A000041)

The smallest index in $B_k$ is $k$, and the largest is $g_k$. For a fixed index $n\in B_k$, $24n=(6k+1)^2-v^2$, with $v=\sqrt{24g+1}$ a positive integer (also at $g=0$). The positive factor pair $(6k+1-v,6k+1+v)$ of $24n$ determines $k$. Thus $n$ can spoil at most $\tau(24n)$ different blocks, where $\tau$ counts positive divisors. For $K\le k\le2K$, all indices are $O(K^2)$. The standard divisor bound $\tau(m)=O_\delta(m^\delta)$ for every $\delta>0$ shows that at most $O_\delta(K^{1-2\epsilon+2\delta})=o(K)$ blocks meet $E$, on choosing $\delta<\epsilon$. In particular one can choose infinitely many disjoint surviving blocks by taking each new $k$ above the largest index of the preceding blocks. On each block the triangle inequality for distance modulo one gives $\sum_{n\in B_k}\|w_n\theta\|\ge\|\theta\|>0$. Summing over the disjoint blocks proves divergence.

Apply Fan's Theorem 1.1 with $\rho=2$, for which $M_\rho=5$. For each fixed integer $M\ge5$ the dyadic counts eventually exceed $M$, so Fan gives $q_{A\setminus F}(T)/T^{M-5}\to\infty$ for every finite $F\subset A$, where $q$ counts distinct subset representations. Taking $M$ arbitrarily large proves the multiplicity assertion. The two parts of an individual Euler identity only verify Fan's divergence condition. Its theorem produces the exact representations.

## Counting the deleted upper indices

Fix $N$ large and $N\le j\le2N$. Uniformly in integers $2\le q\le(2N)^\eta$, we claim there are $O_\eta(N^{1/6}(\log N)^2)$ pairs $(i,j)$ with $w_j=q w_i$. Summing over $q$ and dyadic shells then gives $O_\eta(N^{1/6+\eta}(\log N)^2)$ deletions through $N$. For $\eta<1/3$ this satisfies the preceding sparse-deletion hypothesis.

The growing part of the first Rademacher term gives $\log w_n=F(n)+O(e^{-a\sqrt n})$, $a>0$, where
$$
 F(n)=c u-\log(4\sqrt3\,u^2)+\log(1-1/(cu)),\qquad u=\sqrt{n-1/24}.
$$
The remaining terms and the shift by two are exponentially smaller in relative value. For an exact pair put $r=\log q,\ h=j-i$. Since $r=O_\eta(\log N)$ and $F(n)\sim c\sqrt n$, first $i\asymp N$, and then $h\asymp\sqrt N\,r$ by the derivative estimate. All constants below may depend on $\eta$. [Johansson, formulas (1.4)–(1.8)](https://arxiv.org/pdf/1205.5991)

For the smooth equation $F(i+h)-F(i)=r$, write $v=\sqrt{i+h-1/24}$, $x=c(v-u)$, and $t=1/(c^2 h)$. From $(v-u)(v+u)=h$, the exact smooth equation becomes
$$
 r=x+3\log\frac{1-tx^2}{1+tx^2}
       +\log\frac{1+t(x^2-2x)}{1-t(x^2+2x)} .
$$
Let $x=x(t)$ be the solution near $x(0)=r$. It determines the smooth lower index
$$
 f(h)=\frac{1}{c^2}\left(\frac{1}{4t^2x^2}-\frac{1}{2t}+\frac{x^2}{4}\right)+\frac1{24}.
$$

We need uniform control as $r$ grows. Take the disk $|x-r|\le\rho_0$ with $\rho_0=(\log 2)/4$. For $|t|\le R=\kappa/(1+r)^2$ the two log terms together have modulus $<\rho_0/2$ for an absolute sufficiently small $\kappa>0$, using the log branches at 1. Rouché on the boundary gives exactly one simple solution in the disk, analytic in $t$. Shrinking $\kappa$ if necessary, the derivative of the right side in $x$ differs from 1 by less than $1/2$ on the real disk interval, directly from the formula. At a true discrete pair $c(v-u)=r+O_\eta((\log N)/\sqrt N)$ by the formula for $F$ and $h=O_\eta(\sqrt N\log N)$. The logarithmic residual is exponentially small, so the true $x$ differs from the modeled $x$ by $O(e^{-a'\sqrt N})$. The formula for $f$ converts this into $|i-f(h)|=O(e^{-a''\sqrt N})$, absorbing polynomial factors. In particular each integer lag gives at most one pair for a given $q$.

Solving the equation through degree three gives
$$
 x(t)=r+4r^2t+28r^3t^2+\tfrac43r^4(r^2+174)t^3+O_r(t^4).
$$
Inserting this expansion in $f$, the first term after its quadratic polynomial in $h$ is $C(r)/h$, with $C(r)=4r(r^2-9)/(3c^4)$. To bound the differentiated remainder, $t^2 f(1/(c^2t))$ is bounded on the disk $|t|\le R$ uniformly in $r$, by the formula for $f$ and $|x-r|\le\rho_0$. Its Taylor coefficients of order $m$ are $O(R^{-m})$. Differentiating the terms with $m\ge4$ three times in $h$ and summing the geometric tail for $|t|\le R/2$ gives
$$
 f'''(h)=-6 C(r)h^{-4}+O((1+r)^8h^{-5}).
$$
For integer $q\ge2$, $|C(\log q)|$ has a positive absolute lower bound, since $20<e^3<21$ and the coefficient grows in magnitude at infinity. On the entire lag range between constant multiples of $\sqrt N$ and $\sqrt N\log N$, the derivative has constant sign for each fixed $q$, and
$$
 N^{-2}(\log N)^{-4}\ll |f'''(h)|\ll N^{-2}(\log N)^3 .
$$

Partition that range into intervals of length $L=N^{1/3}/\log N$. Four exact points with distinct lags in one interval would give an integer determinant with rows $(1,h,h^2,i)$. It equals the product of the six positive lag differences (in increasing order) times the third divided difference of the $i$'s. Replacing $i$ by $f(h)$ in the divided difference costs $O(e^{-a''\sqrt N})$, since the nodes are distinct integers. The model divided difference is $f'''(\xi)/6$ for an intermediate $\xi$. The lower bound makes the determinant nonzero. The upper bound makes its absolute value $O(L^6N^{-2}(\log N)^3)=O((\log N)^{-3})<1$. This contradiction permits at most three points per interval. There are $O(N^{1/6}(\log N)^2)$ intervals, as claimed.

## Scope of the perfect-power literature

Merca, Ono and Tsai's Theorem 1 assumes $p(n)=x^2+\ell^a$ with prime $\ell<100,\ a\ge1,\ \ell\nmid x$. The reduction to squares in its second part inherits this hypothesis. The paper lists $p(16)=231$ outside its set. [Merca, Ono and Tsai, Theorem 1](https://arxiv.org/pdf/2501.03754v2)

Chen's Theorem 1.3 gives $\gg_s \sqrt X(\log\log X)^s/\log X$ indices through $X$ in any fixed nonzero partition residue modulo 25, for each fixed positive integer $s$. Our deletion count is little-oh of this bound. Thus the same lower bound holds **among the surviving indices** in each of the following examples. [Chen, Theorem 1.3](https://arxiv.org/pdf/1102.4400)

- At residue $5\bmod25$, the 5-adic valuation of $p(n)$ is exactly one, which excludes every nontrivial perfect power at that index.
- At residue $3\bmod25$, $w_n\equiv5\bmod25$. The weight $w_3=5$ survives because $3^\eta<2$. Consequently the surviving set still has infinitely many dividing pairs with this one lower weight, with quotients tending to infinity. The strong-completeness result allows choosing representations while omitting 5. A representation avoiding every divisibility conflict simultaneously remains the open step.

Run `conda run -n a41 python check_sparse_deletions.py` from this directory to check 128 Euler identities with FLINT and the cubic expansion with SymPy. The asymptotic bounds and the application of Fan's theorem are paper proofs. [Reproduction script](check_sparse_deletions.py)
