# Two partition weights in every residue class for a family of moduli

Write $p(n)$ for the unrestricted partition number and $w_n=p(n)+2$. There is one infinite set $A$ of weights with the following properties.

- No member divides another. Every member, and every underlying $p(n)$ used, has a prime divisor of multiplicity exactly one. In particular both numbers are nonpowers.
- For every positive modulus $m$ with all prime divisors between 5 and 101 inclusive, every residue modulo $m$ is attained by a sum of **two distinct** members of $A$ in infinitely many disjoint pairs. All prime powers and all products of the indicated primes are allowed.
- The same conclusion holds for all moduli supported on a single, explicitly described set of primes of relative density $1/2$, given below.

This is a paper argument using published modular-form results. It yields prescribed residues. The constructed sums can grow past any prescribed target. The two elementary divisibility implications are checked separately in Lean.

## A simultaneous residue criterion

Let $b$ be a positive integer for which $D=24b-1$ is squarefree. Let $\mathcal P_b$ consist of the primes $\ell\ge5$ for which $\ell\nmid p(b)$ and the Legendre symbol $(-D/\ell)$ is $-1$. For **every** positive $M>1$ supported on $\mathcal P_b$, and **every** residue $v\bmod M$, there are arbitrarily large $n$ with $p(n)\equiv v\bmod M$.

Here the relevant input is the sufficient criterion in the **proof** of Theorem 1.3 of Choi and Lee. Their headline density-one theorem alone would not imply this for a specified $M$. Here is the specialization, including the common indices at which the coefficient congruences are used. [Choi and Lee, Sections 2–4](https://arxiv.org/html/2212.00636v2)

1. Write $f(z)=1/\eta(24z)=\sum_{n\ge0}p(n)q^{24n-1}$, of level $576$. The pole classes in Remark 1.4 have the single square-class representative $-1$. By Theorem 4.1 and Remark 4.2, for each $\ell^a\parallel M$ there is a half-integral weight cusp form whose coefficient at $s$ agrees with that of $f$ modulo $\ell^a$ whenever $(-s/\ell)=-1$. The auxiliary weight can be taken sufficiently large for Lemma 3.1.
2. The coefficient at $D$ is $p(b)$, a unit modulo $M$. The squarefree integer $D$ has a prime factor outside $576M$ because $D>1$ and $\gcd(D,576M)=1$. Apply Lemma 3.1, including the congruences in its proof, to get a common auxiliary prime $P$ with $(D/P)=-1$, acting as twice the identity under the Hecke operators modulo all the required prime powers. Take $P$ congruent to $1$ modulo $2\cdot576M$ and prime to $D$. The proof of the lemma imposes this congruence through a cyclotomic field.
3. The recurrence in the proof of Lemma 2.1 then gives, for every $e\ge0$,
   $$
   p\!\left(\frac{D P^{2e}+1}{24}\right)
     \equiv (2e+1)p(b)\pmod M .
   $$
   Indeed $DP^{2e}$ stays in all the required Legendre-symbol classes. The Hecke recurrence has initial coefficient $a_0=p(b)$, then $a_1=3a_0$ and $a_{e+1}=2a_e-a_{e-1}$ modulo each prime power. Since $2p(b)$ is invertible modulo $M$, varying $e$ hits every residue and repeats it infinitely often.

The case $M=1$ requires no congruence. For fixed $b$, quadratic reciprocity and the prime number theorem in arithmetic progressions give relative prime density $1/2$ for $\mathcal P_b$ because $-D$ is a nonsquare fundamental discriminant here. Excluding primes dividing the single nonzero integer $p(b)$ changes only finitely many primes.

## An explicit witness

Take $b=446289691$, so $D=10710952583=113\cdot94787191$ is squarefree. Euler's criterion gives $(-D/\ell)=-1$ at all 24 primes between 5 and 101. For their product $B$ the remaining check is

$$
 B=38810394059749560150010552813417893845,\qquad
 p(b)\bmod B=6511732827213424785968370128328490259,\qquad
 \gcd(p(b),B)=1.
$$

FLINT and SymPy independently returned the same entire 78,147-bit value. The check in this workspace factors $D$, tests every symbol, and compares the exact partition numbers from both implementations. All these numerical checks ran outside Lean.

## Nonpowers on one sequence of indices

For each $\varepsilon>0$ there is an auxiliary prime $P$ for which both $p(n_e)$ and $p(n_e)+2$ have a prime factor of multiplicity one on a set of exponents $e$ of natural density greater than $1-\varepsilon$, where $n_e=(DP^{2e}+1)/24$. Here $P$ can depend on $\varepsilon$.

Take any finite set $S\subset\mathcal P_b$ and use $M=\prod_{\ell\in S}\ell^2$. Over one period $e\bmod M$, the affine function $(2e+1)p(b)$ visits each residue exactly once. For a given $\ell$, the proportion for which $\ell$ divides the partition number exactly once is $a_\ell=(\ell-1)/\ell^2$; the same holds for the shifted partition number, on a disjoint set of residues modulo $\ell^2$. The Chinese remainder theorem and inclusion-exclusion give the exact proportion on which **both** values have such certificates in $S$ as

$$
1-2\prod_{\ell\in S}(1-a_\ell)+\prod_{\ell\in S}(1-2a_\ell).
$$

For the 24 verified primes this exceeds $0.35168$. The reciprocals of the primes in $\mathcal P_b$ have divergent sum by Dirichlet's theorem on primes in arithmetic progressions (equivalently, use partial summation with the prime number theorem in these fixed progressions). Taking larger finite $S$ sends both products to zero. This estimates a periodic set of **exponents** on the indicated sparse sequence. It gives no density estimate among all partition indices.

## A single antichain

Schedule every pair $(m,r)$, with $m$ supported on $\mathcal P_b$ and $r$ a residue modulo $m$, infinitely often. At a stage write $r=u+v\bmod m$ with both $u,v$ units. For each $\ell\mid m$, choose $u$ modulo $\ell$ different from $0$ and $r$, and then lift and use the Chinese remainder theorem. This works since $\ell\ge5$. When $m=1$ there is no restriction.

Choose two new weights in succession, first with residue $u$, then with residue $v$. For each choice let $s$ be its prescribed unit residue. The previously chosen weights have designated primes dividing them, one per weight. Choose two distinct fresh primes $q,h$ of $\mathcal P_b$ outside $m$, outside all designated primes, and outside the prime divisors of the old weights. Impose

- $w_n\equiv s\bmod m$,
- $w_n\equiv1\bmod q_i$ for every old designated prime $q_i$ outside $m$,
- $w_n\equiv q\bmod q^2$ and $p(n)\equiv h\bmod h^2$.

Every condition is a congruence on $p(n)$. They combine by the Chinese remainder theorem. For an old $q_i$ dividing $m$, the unit condition on $s$ already ensures $q_i\nmid w_n$. The simultaneous residue criterion supplies $n$ larger than all previously chosen indices. Designate $q$ for this weight.

The new designated prime divides no old weight, and each future choice avoids it. Thus it divides exactly one member of the final set. Divisibility of one weight by another would transfer its designated prime to that other weight. The two square-modulus congruences give a prime of multiplicity one in $w_n$ and in $p(n)$. The two weights of the stage sum to $r$ modulo $m$. Repeating the stage gives pairwise disjoint representations of the residue.

For example, a coprime residue $s$ can be realized by a single such newly chosen weight as well. What is missing for the original problem is control of the size of the next weight and equality to a prescribed sum. Even the set of **all** sums of two partition weights has only $O((\log X)^4)$ values up to $X$, by the partition asymptotic. Any proof reaching every large integer must use representations of unbounded length, since the same count for at most $d$ summands is $O_d((\log X)^{2d})$ for each fixed $d$. [Rademacher](https://doi.org/10.1112/plms/s2-43.4.241)
