# A partial result on Sun’s partition-sum conjecture

Write $w_n=p(n)+2$ for $n\ge1$. A representation is a finite subset of these weights with the specified sum. Two representations are distinct if their sets of weights differ. An antichain is a set in which no distinct member divides another.

**Claim.** There is a single infinite antichain $A$ of partition weights with the following property. For every $m\ge1$ coprime to 6, every residue $r\bmod m$, and every positive integer $j$, there are arbitrarily large integers $t\equiv r\pmod m$ with at least $t^j$ distinct representations using only members of $A$.

This is a paper argument. It leaves open whether each prescribed integer greater than 2 other than 6 has a representation, and whether $p(n)$ can be a nontrivial perfect power.

## Extending a finite antichain

Suppose $E$ is a finite antichain and each of its members has a prime divisor at least 5. Choose one such divisor for each member. Let $M$ be $m$ times the product of the chosen divisors. It is coprime to 6. Ahlgren and Ono’s congruence theorem for composite moduli gives a fixed arithmetic progression of positive indices $n\equiv b\pmod D$ on which $M\mid p(n)$. For $M=1$ use all indices. Along this progression, $w_n\equiv2\pmod M$. Every such weight greater than the maximum of $E$ is incomparable with every member of $E$. The modulus and the progression can depend on the entire finite set. [Ahlgren and Ono, Theorem 3 and the sentence following it](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

We need many weights in this progression that can be used together and that themselves have a prime divisor at least 5. The following estimates give both properties. All logarithms are natural.

### Smooth approximation to the weights

Put $c=\pi\sqrt{2/3}$ and $s=x-1/24$. The first term of Rademacher’s series gives, for some $a>0$,

$$
 \log w_n=F(n)+O(e^{-a\sqrt n}),\qquad
 F(x)=c\sqrt{s}-\log(4\sqrt3\,s)+\log(1-1/(c\sqrt{s})).
$$

Indeed the growing exponential in the first term gives the displayed expression before taking the logarithm. The remaining terms, the decaying exponential in the first term, and the added 2 are exponentially smaller in relative size. For each fixed $d\ge1$, differentiation of the explicit function gives $F^{(d)}(x)\sim c(1/2)(1/2-1)\cdots(1/2-d+1)x^{1/2-d}$. No derivative of the discrete error is used. [Rademacher, *On the Partition Function p(n)*](https://doi.org/10.1112/plms/s2-43.4.241)

### A bound on values supported on two primes

For any fixed $0<\delta<1/8$, every sufficiently large index window $[N,N+N^\delta]$ has the following property. Given **any two primes** $a,b$, at most three indices in the window have $w_n$ supported on $\{a,b\}$. The same holds for $p(n)$. The threshold is uniform in the primes.

Suppose four indices $x_0<x_1<x_2<x_3$ violate the claim. Write $L=N^\delta$, $w_{x_i}=a^{e_i}b^{f_i}$ with $0\le e_i,f_i=O(\sqrt N)$, and $y_i=\log w_{x_i}$. For $d=2,3$ write $V_d=\prod_{0\le i<j\le d}(x_j-x_i)$. Multiply the divided difference of the $y_i$ at the first $d+1$ nodes by $V_d$, calling the result $U_d$. The coefficient of $y_i$ is, up to sign, the Vandermonde product of the other $d$ nodes. Thus $U_d=A_d\log a+B_d\log b$ with integer coefficients satisfying

$$
 |A_2|,|B_2|\ll L\sqrt N,\qquad |A_3|,|B_3|\ll L^3\sqrt N .
$$

The mean-value theorem for divided differences of $F$ and its explicit derivatives give

$$
 |U_2|\asymp V_2 N^{-3/2},\qquad |U_3|\asymp V_3 N^{-5/2}.
$$

These estimates are uniform in the nodes. Before multiplication by $V_d$ the error from replacing $y_i$ by $F(x_i)$ is exponentially small, since each product of nonzero integer node differences in a denominator has absolute value at least 1.

Now $(A_2B_3-A_3B_2)\log b=A_2U_3-A_3U_2$. Since $V_2\le L^3$ and $V_3\le L^6$, the right side is $O(L^7/N^2+L^6/N)=o(1)$. The integer determinant must vanish because $\log b\ge\log 2$. Both coefficient vectors are nonzero and parallel. In any coordinate where the third-order vector is nonzero, its integer coordinate has absolute value at least 1. Consequently $|U_2/U_3|\ll L\sqrt N$. On the other hand $V_3/V_2=\prod_{i<3}(x_3-x_i)\le L^3$, so the divided-difference estimates give $|U_2/U_3|\gg N/L^3$. This is impossible for $L=N^\delta$ with $\delta<1/8$.

The first-term estimate also holds for $\log p(n)$, so the proof carries over to unshifted partition numbers. Taking $a=2,b=3$ shows that most candidate weights have a prime factor at least 5. In particular, blocks of eight consecutive entries on any fixed progression eventually have at most three exceptions. This gives the half-density lower bound used below.

For each fixed pair of primes, this also bounds the number of such indices through $X$ by $O_\varepsilon(X^{7/8+\varepsilon})$, uniformly in the pair. Cover each dyadic interval $[Y,2Y]$ by $O(Y^{1-\delta})$ windows of length $\lfloor Y^\delta\rfloor$ and sum the bounds. An individual perfect power can have an arbitrary prime support, and the estimate allows isolated exceptions even for a fixed pair.

### Dividing pairs within a band

Fix $R>1$, put $H=\log W$, and consider all weights in $[W,RW]$. The number of dividing pairs in this band is $O_R(1)$, uniformly as $W\to\infty$.

For details, let $G$ be the inverse of $F$ on its eventually increasing branch. The derivative estimates give $G'(y)\sim 2y/c^2$ and $G''(y)\to 2/c^2$. If $w_j=q w_i$ and both weights lie in the band, then $2\le q\le R$. With $y=\log w_i$, inversion of the exponentially accurate approximation gives

$$
 j-i=G(y+\log q)-G(y)+O_R(e^{-a' H})
$$

for some $a'>0$. The factor $O(H)$ from the derivative of the inverse has been absorbed into the exponential. For fixed $q$, the main term has derivative tending to $2\log q/c^2>0$. As $y$ traverses a segment of length $\log R$, it crosses only $O_R(1)$ possible integer differences $j-i$. Also, consecutive $\log w_i$ in the band are separated by $\gg_R 1/H$, by the same first-term estimate. Consequently each integer difference can occur for at most one lower index for large $H$. Summing over the finitely many quotients gives the claimed bound.

The progression contributes $(2\log R/(c^2D)+o(1))H$ weights to the band, by the inverse derivative estimate. Remove weights with no prime factor beyond 3, then remove the upper endpoint of each dividing pair. At least $(\log R/(c^2D)+o(1))H$ weights remain. They form an antichain, are compatible with $E$, and can be included in the finite set at the next stage.

## Subset sums in a prescribed residue class

Fix $m,r,j$ and the previous finite set $E$. First find $D$, then choose a **fixed** $R$ so large that $\log R/(c^2D)>(j+3)/\log2$. Only after these choices take $W$ sufficiently large. There are enough surviving weights to reserve $m-1$ and select another $k=\lceil(j+2)H/\log2\rceil$. Their $2^k$ subsets have at most $1+kRW$ distinct sums. Some sum $t_0$ occurs at least $2^k/(1+kRW)$ times. For large $W$ this exceeds $((k+m)RW)^j$, since $R,m,j$ are fixed and $W/(\log W)^{j+1}\to\infty$. In particular $t_0>0$ and $t_0\ge W$.

Every reserved weight is $2\bmod m$. Since $m$ is odd, adding a fixed number between 0 and $m-1$ of the reserved weights sends $t_0$ into the specified residue class. The resulting $t\le (k+m)RW$ has at least $t^j$ representations. All use the same finite antichain. Adjoin the selected and reserved weights to $E$. Starting with the empty set, repeat each triple $m,r,j$ infinitely often with successive disjoint bands tending to infinity. The union is the asserted single antichain.

The argument chooses $t_0$ by counting subsets. It gives no control of its exact value within a residue class. The lower endpoint of the next band also depends on all earlier choices.
