# How large can all the summands be?

Let $w_n=p(n)+2$ for $n\ge1$, $H=\log T$, $d=3/\pi^2$, and $u=\lambda T/H$ for fixed $\lambda>0$. A support is a finite set of distinct positive indices. This note estimates how many genuine divisibility-antichain supports have their sum close to $T$ and every weight at least $u$.

- For each fixed $B>0$, the number of such supports with sum in $[T-uH^{-B},T]$ is $T^{E(\lambda)+o(1)}$, even when we prescribe any one residue of the sum modulo a fixed $m$ coprime to 6. The same exponent holds if we count all supports with sum at most $T$ and minimum weight at least $u$. The exponent counts supports, so several may give the same integer.
- There is a critical $\lambda_* \approx 0.08018638$. If $\lambda>\lambda_*$, integers $t$ representable with all summands at least $\lambda t/\log t$ have natural density zero. For $\lambda<\lambda_*$ there are more than $T^{1+\epsilon}$ genuine supports in the indicated window for some $\epsilon>0$. The distribution of their sums at individual integers remains open.
- In an exact finite test, every target from $2^{31}$ to $2^{32}$ inclusive has a representation using only weights of indices 76 through 112. No two divide one another. The uniform minimum of $w_{76}=9\,289\,093$ is optimal on this interval, even allowing unrestricted larger partition weights.

The asymptotic statements are paper arguments. They study the extra minimum-summand restriction. The original conjecture permits smaller terms. [Problem statement](https://lefttosolve.com/p/oeis-a000041)

## The counting exponent

The first Rademacher term gives the local density of weights. For fixed $R>1$ and continuous $b$ on $[1,R]$,
$$
 \frac1H\sum_{u\le w_n\le Ru} b(w_n/u)
 \ \longrightarrow\ d\int_1^R b(x)\,\frac{dx}{x}.
$$
Indeed, writing $c=\pi\sqrt{2/3}$, the inverse of the smooth approximation to $\log w_n$ has derivative asymptotic to $2\log w_n/c^2$. Interval counts give the formula first for step functions, and then by uniform approximation. Deleting the upper endpoints of all dividing pairs in this band costs $O_R(1)$ entries and makes the whole set an antichain. For this fact, each quotient is an integer $2\le q\le R$. If $I$ is the inverse approximation, $I(y+\log q)-I(y)$ has derivative tending to $2\log q/c^2>0$. Over the fixed log-width it meets $O_R(1)$ possible integer lags, each attained by at most one exact pair because adjacent log weights are separated by order $1/H$ and the inverse error is exponentially small in $H$. [Band estimate](antichain-extension.md) · [Johansson, first Rademacher term and error bounds](https://arxiv.org/pdf/1205.5991)

Define
$$
 E(\lambda)=\inf_{s>0}\left(\frac{s}{\lambda}
             +d\int_1^\infty\log(1+e^{-sx})\,\frac{dx}{x}\right).
$$
The unique minimizer solves $s=d\lambda\log(1+e^{-s})$. For the upper bound on the number of supports, multiply $\prod_{w_n\ge u}(1+e^{-s w_n/u})$ by $e^{sT/u}$. Each support of sum at most $T$ contributes at least one. In the log product, passing to the infinite upper integration limit is justified by bounding each dyadic band $[2^ku,2^{k+1}u]$ by $O(H+k)$ entries and each term by $e^{-s2^k}$. The local density formula now gives the upper exponent.

For the matching lower bound fix $R>1+2/(d\lambda)$ and discard the $O_R(1)$ upper endpoints described above. Write $x_n=w_n/u$ for the remaining band and take independent choices with probabilities $b_n=1/(1+e^{s_Tx_n})$. Let $Z=\sum x_n X_n$, where $X_n$ are the selection indicators. Set $h=H^{-B}$ and choose $s_T$ so that $\mu=\mathbb EZ=T/u-h/2$. By monotonicity and the density formula, $s_T\to s_R>0$, where
$$
 d\int_1^R\frac{dx}{1+e^{s_R x}}=\frac1\lambda .
$$
The probabilities are uniformly bounded away from zero and one for this fixed band, and $\sigma^2=\operatorname{Var}Z\asymp_{\lambda,R} H$.

We show below that $\Pr(|Z-\mu|\le h/2)\gg h/\sqrt H$. Each support there has probability $e^{-s_T Z}/\prod_n(1+e^{-s_T x_n})$. Consequently the lower exponent is at least
$$
 E_R(\lambda)=s_R/\lambda+d\int_1^R\log(1+e^{-s_Rx})\,dx/x .
$$
As $R\to\infty$, $s_R$ increases to the positive minimizer for $E$. Dominated convergence gives $E_R\to E$. Taking the limit in $T$ first proves the asserted exponent, entirely with genuine antichains for the lower bound.

For an explicit example take $\lambda=1/25$ and $R=512$. The integral equation for $s_R$ is equivalent to $d[\log(1+e^{-s})-\log(1+e^{-512s})]-25s=0$. Evaluations at $0.008$ and $0.0085$ have opposite signs, positive then negative. Lower rectangles on the nine dyadic intervals give
$$
 E_{512}\ \ge\ 25(0.008)+d\log(2)\sum_{k=1}^9\log(1+\exp(-0.0085\cdot2^k))\ >\ 1.06022 .
$$
The signs and last inequality were checked using Arb interval arithmetic at 100-bit precision. Taking $B=2$, there are eventually more than $T^{1.06}$ antichain supports with sums in $[T-T/(25\log^3 T),T]$ even in each prescribed residue class of any fixed modulus coprime to 6. All summands lie between $T/(25\log T)$ and $512T/(25\log T)$.

At the minimizer, $E=d[\log(1+e^{-s})+\int_s^\infty\log(1+e^{-v})\,dv/v]$. This decreases continuously from infinity to zero as $s$ increases, and $\lambda=s/[d\log(1+e^{-s})]$ increases from zero to infinity. Solving $E=1$ numerically gives $s\approx0.01669201347$ and the stated $\lambda_*$. If $\lambda>\lambda_*$ choose $\delta>0$ so that $\lambda/(1+\delta)>\lambda_*$. In $[X,(1+\delta)X]$, every target satisfying the minimum restriction contributes a support counted by the upper bound at $T=(1+\delta)X$ with cutoff at least $(\lambda/(1+\delta))T/\log T$. There are $O(X^{1-\epsilon})$ such targets for some $\epsilon>0$. Summing over geometric intervals proves the density claim.

## A local estimate for the sum

Write $e(z)=\exp(2\pi i z)$ and $\phi(\xi)=\mathbb E e(\xi Z)$. Independence gives
$$
 |\phi(\xi)|\le\exp\left(-2\sum_n b_n(1-b_n)\sin^2(\pi\xi x_n)\right).
$$
For each fixed $A>0$ and $\epsilon>0$, uniformly for $\epsilon\le|\xi|\le H^A$, this is at most $e^{-\gamma H}$ for some $\gamma>0$. For bounded $\xi$ away from zero this follows from the density formula, since $\int_1^R\sin^2(\pi\xi x)\,dx/x$ is positive and continuous there. For $|\xi|\to\infty$ in the stated range, the following differencing argument gives $\sum_n e(\xi x_n)=o(H)$, which yields the bound on $\phi$. The omitted indices cost $O_R(1)$ in this sum.

Use the smooth growing first Rademacher term $G$ for $w_n$. Replacing $w_n$ by $G(n)$ incurs phase error $O_R(H^A e^{-aH})$. On the band the index interval has length $\asymp_R H$, and for every fixed $k\ge1$, $G^{(k)}(z)/u\asymp_{k,R}H^{-k}$ uniformly throughout the interval. This follows by differentiating the explicit $G$, whose leading derivative term is $G(z)(c/(2\sqrt z))^k$. In particular these derivatives are positive eventually. [Explicit smooth approximation](near-target-sums.md)

Take $k>A+2$ integral, $y=|\xi|$, and $D=\lfloor H y^{-1/k}\rfloor$. Along any sequence $y\to\infty$ under consideration, $D\to\infty$ and $D=o(H)$. Apply the van der Corput differencing inequality $k-1$ times with shifts from 1 through $D$. Fix $0<\tau<1$. For shifts all in $[\tau D,D]$, the derivative in absolute value of the resulting phase is between constant multiples of $\tau^{k-1}y^{1/k}/H$ and $y^{1/k}/H$. Integrate the $k$th derivative over the shift rectangles to see this. The derivative is monotone by positivity of the next derivative. The upper bound is $o(1)$, so the first derivative test bounds each such sum by $O_{k,R,\tau}(H/y^{1/k})=o(H)$. The omitted boundary terms are $O_k(D)$ per interval. A proportion $O_k(\tau)$ of shift tuples have a small coordinate. Iterated Cauchy–Schwarz and differencing thus bound the limsup of the normalized original sum in absolute value by $O_k(\tau^{1/2^{k-1}})$. Sending $\tau$ to zero proves the estimate. The argument applies on every fixed index progression by scaling each differentiation by its fixed stride.

For completeness, take a nonzero smooth function $0\le K\le1$ supported in $(-1/2,1/2)$. Fourier inversion for $\mathbb E K((Z-\mu)/h)$ gives the integral of $h\widehat K(h\xi)e(-\mu\xi)\phi(\xi)$. At $|\xi|\le\epsilon$ with $\epsilon R$ small, the product bound gives $e^{-c_1 H\xi^2}$. At $\xi=v/\sigma$, the centered product tends to $e^{-2\pi^2v^2}$ by Taylor expansion, with cubic remainder $O_R(H|v/\sigma|^3)$ for bounded $v$. Dominated convergence gives a positive main term $h\widehat K(0)/(\sqrt{2\pi}\sigma)$. The region $\epsilon\le|\xi|\le H^{B+2}$ contributes $o(h/\sigma)$ by the exponential bound. Beyond that region the rapid decay of $\widehat K$ gives $O_L((hH^{B+2})^{-L})$ for every fixed $L$. This proves the probability estimate.

## What exact equality still requires

For an exact target, set the tilt so that $\mu=T/u$. Lattice inversion gives
$$
 \Pr(uZ=T)=\frac1u\int_{-u/2}^{u/2} e(-\xi T/u)\phi(\xi)\,d\xi .
$$
For every fixed $A>0$ the integral through $|\xi|\le H^A$ is $(1+o(1))/(\sqrt{2\pi}\sigma)$. Exact coverage would follow if the real contribution of the rest were greater than $-(1-\delta)/(\sqrt{2\pi}\sigma)$ uniformly in large integer $T$, for some fixed $\delta>0$ and suitable fixed $\lambda,R$. Since the band is already an antichain, this would handle quotients of every size. A separate effective threshold or finite bridge would still be needed for the original all-target statement.

Some high frequencies can be removed. Fix a reduced rational $a/m$ with a prime $\ell\ge5$ dividing $m$. In each neighborhood $\xi=u a/m+\beta$, $|\beta|\le H^A$, the same product satisfies $|\phi(\xi)|\le e^{-\gamma_m H}$ for fixed $m,R,\lambda,A$. Indeed, the Ahlgren–Ono congruence theorem supplies a fixed positive-stride progression with $p(n)=0\bmod\ell$. It contributes $\asymp H$ entries in the band even after the bounded deletions. Multiplying the phase by $m/\ell$ on these entries gives $2a/\ell+(m/\ell)\beta x_n$ modulo one. For bounded $\beta$ the sine-square integral on the progression has positive minimum on compact sets, including at zero since $\ell\nmid 2a$. For $|\beta|\to\infty$ use the progression version of the differencing estimate. Transfer the bound back with $|\sin(kv)|\le k|\sin v|$. The constants depend on the fixed denominator. Denominators supported on 2 and 3, growing denominators, and the remaining signed integral are open in this approach. [Ahlgren and Ono, Theorem 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

For the residue assertion above, return to the tilt $\mu=T/u-h/2$. Insert the exact indicator $m^{-1}\sum_{j=0}^{m-1}e(j(uZ-r)/m)$ into the expectation of the smooth window. The $j=0$ integral gives the previous main term divided by $m$. For $j\ne0$, the transform sees $\phi(uj/m+\xi)$. Each reduced denominator has a prime at least 5 because $\gcd(m,6)=1$. The bound just proved makes the integral over $|\xi|\le H^{B+2}$ negligible, and the transform tail is again negligible. Every prescribed residue therefore has tilted probability $\gg_m h/\sqrt H$ in the window, enough for the same lower exponent. The modulus stays fixed as $T$ grows.

## An exact finite bridge with large summands

For each $e$ from 18 through 32 the verifier considers every integer of $[2^{e-1},2^e]$. It adds all eligible weights in decreasing order until every bit of that target interval is attainable. Immediately before the last addition it records a missing target. This proves optimality of the minimum weight even allowing all larger weights. With that minimum fixed, it then adds weights in increasing order until the interval is covered again, testing every pair in this narrower band for actual divisibility. Selected rows are below. [C++20 verifier](check_minimum_summand.cpp)

| $e$ | First and last indices | Minimum weight | Maximum weight used | Unattainable using only larger weights than the minimum |
|---:|:---|---:|---:|---:|
| 18 | 23–44 | 1,257 | 75,177 | 131,870 |
| 22 | 35–60 | 14,885 | 966,469 | 2,097,374 |
| 26 | 50–80 | 204,228 | 15,796,478 | 33,561,565 |
| 30 | 67–101 | 2,679,691 | 214,481,128 | 536,874,237 |
| 32 | 76–112 | 9,289,093 | 761,002,158 | 2,147,748,308 |

At the last missing target, allowing the minimum again gives a representation using indices $76,80,82,86,89,93,98,100,101,105,107,110$.

Compile and run from this directory with the commands below. The largest case uses about 532 MiB. A separate check used FLINT for the partition numbers, GMP subset-sum bits for coverage, and a meet-in-the-middle enumeration over all 45 larger eligible weights for the final missing target. The finite calculation optimizes the minimum summand in this range. Existing certificates cover much larger targets when smaller summands are allowed.

```sh
c++ -std=c++20 -O3 check_minimum_summand.cpp -o /tmp/a41-band
/tmp/a41-band
```
