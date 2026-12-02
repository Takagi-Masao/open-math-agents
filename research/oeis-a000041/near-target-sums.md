# Consecutive antichain sums near prescribed targets

Let \(p(n)\) be the ordinary partition function and \(w_n=p(n)+2\) for \(n\ge1\). A representation is a subset of distinct weights with the stated sum, with no member dividing another. All logarithms are natural.

**Result.** Put \(B=36\,810\,569\,610\,930\,281\,427\,848\). There is a constant \(\kappa>0\) such that for every sufficiently large integer \(T\), the interval

\[
 [T-T\exp(-(\log\log T)^2/200),\,T]
\]

contains \(B\) consecutive integers, each with at least \(\exp(\kappa\log T\log\log T)\) distinct representations. All those representations use subsets of one finite antichain, which may depend on \(T\). This is a paper proof with one finite computation, specified below. Only the two elementary subset-sum extension lemmas have been checked in Lean. The argument leaves a growing absolute error at the prescribed target.

## Approximating a target on a fixed progression

Fix an arithmetic progression of positive indices with common difference \(D\ge1\). For every sufficiently large \(U\), we first construct a sum \(S\le U\) on this progression with

\[
 U-S\le U\exp(-(\log\log U)^2/150).
\]

If \(K\) is the number of summands, all of them are \((1+o(1))U/K\), and each exceeds \(S/(K+1)\). This last condition implies that the largest weight is less than twice the smallest.

Write \(H=\log U\), \(r=\lfloor\log H/100\rfloor\), \(c=\pi\sqrt{2/3}\). For every \(h=r,r-1,\ldots,1\) and every dyadic integer \(s=1,2,4,\ldots\le H^{0.6}\), take \(4\cdot2^r\) disjoint blocks. A block has locations \(0,Ds,\ldots,(2^h-1)Ds\) relative to its start. Place them consecutively on the progression, starting at an anchor \(n\). In a block put the coefficients of

\[
 \prod_{i=0}^{h-1}(E^{2^iDs}-1)
\]

on these locations, where \(E\) shifts the index by one. The coefficients are \(+1\) or \(-1\) according to binary digit parity, with exactly \(2^{h-1}\) of each. Choose either all negative locations or all positive locations in each block. The span \(L\) in ordinary indices is \(O_D(4^r H^{0.6})<H^{0.63}\), by summing the two geometric series in \(s\) and \(2^h\). If \(d\) is the number of allowed strides, then

\[
 K=4\cdot2^r(2^r-1)d
   =H^{(\log 4)/100+o(1)}.
\]

In particular \(H^{0.013}<K<H^{0.015}\) eventually.

### Uniform sizes of the exchanges

With \(u=x-1/24\), put

\[
 G(x)=\frac{\exp(c\sqrt u)}{4\sqrt3\,u}
       \left(1-\frac1{c\sqrt u}\right),\qquad F=\log G .
\]

For some \(a>0\), \(w_k=G(k)(1+O(e^{-a\sqrt k}))\). For example, take two terms of the Hardy–Ramanujan–Rademacher formula. The second term and the remainder bound at \(N=2\) are exponentially smaller than \(G(k)\). The decaying exponential in the first term and the added 2 obey the same relative bound. [Johansson, equations (1.4)–(1.8)](https://arxiv.org/abs/1205.5991)

For \(n\asymp H^2\), write \(W=G(n)\), \(\lambda=c/(2\sqrt n)\). Uniformly for \(x\in[n,n+L+D]\) and \(1\le h\le r\),

\[
 G^{(h)}(x)=(1+o(1))W\lambda^h .
\]

Indeed \(F'(x)=\lambda+O_D(H^{-2})\) there. The explicit formula gives an analytic branch of \(F\) and \(F''=O(H^{-3})\) throughout disks of radius \(h/\lambda=O(H\log H)\) about these \(x\), whose real parts are \(\asymp H^2\). Taylor's formula along the complex segment gives
\[
 G(x+z)/G(x)=e^{\lambda z}\{1+O_D((\log H)^2/H)\}
\]
on the circle of that radius. Cauchy's coefficient bound applied to the difference from \(e^{\lambda z}\) costs a relative factor at most \(h! e^h/h^h=O(\sqrt h)\) for the \(h\)-th derivative. This gives relative error \(o(1)\). Also \(G(x)/W=1+O_D((L+D)/H)\).

Integrate \(G^{(h)}\) over the product of the \(h\) shift intervals. The signed difference between the two block sums is positive and is uniformly \((1+o(1))A_{h,s}\), where
\[
 A_{h,s}=W(D\lambda)^h 2^{h(h-1)/2}s^h.
\]
Replacing \(G\) by the exact weights costs \(O(2^r W e^{-a' H})\). Even the lower bound \((D\lambda)^h\ge\exp(-O((\log H)^2))\) absorbs this error.

### Filling the residual from below

Let \(b(n)\) be the total of the negative locations in all blocks. This is increasing in the progression anchor. Take the last anchor with \(b(n)\le U\). It has \(n\asymp H^2\) since anchors near \(H^2/(4c^2)\) and \(4H^2/c^2\) have totals respectively below and above \(U\), using the first-term estimate and \(K=H^{O(1)}\). At this anchor \(b(n)\sim KW\). The same estimate and the derivative bound give \(b(n+D)-b(n)=O_D(KW/H)=o(W)\), so \(U\sim KW\).

Process the gains in the stated order, with strides increasing within each order. If the old gains have total \(P\) and approximate every real in \([0,P]\) from below to tolerance \(\delta\), a new gain \(g\le P+\delta\) preserves the tolerance on \([0,P+g]\). Use the previous approximation for \(x\le P\), use the exact total \(P\) for \(P<x<g\), and otherwise add \(g\) to an approximation of \(x-g\).

Take \(\delta=2A_{r,1}\). The first group has every gain at most \(\delta\). At a doubled stride the expected gain increases by \(2^h\), covered by the \(4\cdot 2^r\) preceding copies even with the uniform relative errors. On passing from \(h\ge2\) to \(h-1\), the ratio \(A_{h,s_{\max}}/A_{h-1,1}=D\lambda\,2^{h-1}s_{\max}^h\) tends uniformly to infinity, since \(s_{\max}\ge H^{0.6}/2\). This verifies the induction condition at every exchange. A single largest first-order gain has size \(\asymp_D WH^{-0.4}\), which exceeds the residual bound \(O_D(KW/H)\). We can therefore approximate \(U-b(n)\) as asserted.

In detail, \(\log(\delta/W)=(-1/100+(\log 2)/20000)(\log H)^2+O_D(\log H)\), which gives the exponent \(1/150\). All chosen weights have maximum-to-minimum ratio \(1+O_D((L+D)/H)\). Since \(K(L+D)/H=o(1)\), their total is strictly less than \(K+1\) times their minimum.

## Consecutive sums and multiplicity

Take the two arrays of small indices called lower_seed_indices and extension_indices in the certificate, and remove index 9, whose weight is 32. The remaining 417 weights form an antichain \(E\). Each has a prime factor greater than 3. Their subset sums contain every integer of
\[
 [l,u]=[4630,\,36\,810\,569\,610\,930\,281\,432\,477].
\]
Direct subset-sum bit operations give the full seed interval \([4630,593285]\) from 31 weights. Each of the following 386 weights is at most the number of integers already covered, so the two translates meet or touch. The verifier checks these inequalities, all prime-support conditions by removing factors of 2 and 3, and all pairwise divisibilities. [Certificate](interval-2026.json) · [Verifier](check_exact_interval.py)

Choose one prime \(q>3\) from each weight of \(E\). By the Ahlgren–Ono congruence theorem for moduli coprime to 6 there is a fixed progression on which \(p(n)\) vanishes modulo the product of the distinct chosen primes. Each larger weight in the progression is \(2\bmod q\) for every chosen \(q\), hence is incomparable with every member of \(E\). Write \(D\) for its fixed step. [Ahlgren and Ono, Theorem 3 and the sentence following it](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/)

Now put \(H=\log T\), \(Y=T/H^{1.006}\), \(Z=2T/H^{0.012}\). Among all weights in \([Y,Z]\), there are \(o(H)\) ordered pairs consisting of a smaller weight and a larger multiple. To see this, take the increasing inverse \(I\) of \(F\) near infinity. The explicit \(F\) gives \(I'(y)\sim 2y/c^2\) and \(I''(y)\to 2/c^2\), by differentiation of the inverse. Uniformly in this band, \(i=I(\log w_i)+O(e^{-a''H})\) for some \(a''>0\). For any possible quotient \(2\le q\le Z/Y\le H^{0.995}\), put \(J_q(y)=I(y+\log q)-I(y)\). Its derivative is \(\asymp\log q\), uniformly, by integration of \(I''\). If \(w_j=q w_i\), then \(J_q(\log w_i)\) is exponentially close to the integer \(j-i\). As \(y\) traverses the band, whose logarithmic width is \(O(\log H)\), only \(O(1+\log q\log H)\) integers are possible. Each can occur for at most one \(i\), since consecutive values of \(\log w_i\) are separated by \(\gg 1/H\). Summing over \(q\) gives \(O(H^{0.995}(\log H)^2)=o(H)\).

Take all weights of the fixed progression in \([Y,T/(100H)]\), deleting any that are endpoints of dividing pairs anywhere in \([Y,Z]\). The resulting set \(A\) has \(\gg_D H\log H\) members. Indeed the inverse estimate gives \((2H/c^2+o(H))(0.006\log H-\log 100)/D+O(1)\) progression entries before deletion. Their total is at most \(T/50\) eventually. For the latter bound, each dyadic band with top \(V\) between \(Y\) and \(T/(100H)\) has at most \(H\) weights, since \(I'(\log V)\sim 2H/c^2\) and \(2\log 2/c^2<1\). Sum the geometric series of these upper bounds, including the last partial band.

The \(2^{|A|}\) subsets yield at most \(T+1\) different integer sums. Some single sum \(t\le T/50\) thus has at least \(\exp(\kappa H\log H)\) distinct representations in \(A\), for a fixed \(\kappa>0\). Apply the preceding approximation on the same progression to \(U=T-t-u\), obtaining \(S\le U\). Since \(U\asymp T\) and \((\log U)^{0.013}<K<(\log U)^{0.015}\), every weight chosen for \(S\) lies strictly above \(T/(100H)\) and below \(Z\) for sufficiently large \(T\). All are compatible with \(A\) by the deletion, with one another by their size, and with \(E\) by the congruence.

The consecutive integers \(t+S+l,\ldots,t+S+u\) each retain the full multiplicity of \(t\). The right endpoint is at most \(T\), and the distance from the left endpoint to \(T\) is at most \(U\exp(-(\log\log U)^2/150)+B-1\). This is at most \(T\exp(-(\log\log T)^2/200)\) eventually. The interval position and the threshold are existential.

## Why a fixed small correction does not reach every target by this construction

Suppose \(S\le X\) has \(K\) distinct summands, each greater than \(S/(K+1)\), with least weight \(w_n\). Their total excess over \(Kw_n\) is less than \(w_n\), so each summand is below \(2w_n\). For large \(n\), throughout this band
\[
 w_{n+j}-w_n\ \ge\ (1-o(1))\frac{\pi^2}{3}\frac{j\,w_n}{\log w_n}.
\]
Indeed the indices in the band are \(n+O(\sqrt n)\) by the inverse estimate. Successive logarithmic increments are \((1+o(1))c/(2\sqrt n)\) uniformly there, and \(\log w_n\sim c\sqrt n\). Sum the logarithmic increments and use \(e^z-1\ge z\). Thus the distinct positive offsets have sum at most \((3/\pi^2+o(1))\log X\). Anchors from any fixed finite prefix contribute only finitely many supports.

The number of subsets of distinct positive integers with total at most \(Q\) is bounded by \(\exp(vQ)\prod_{j\ge1}(1+e^{-vj})\) for \(v>0\). Bounding the logarithm of the product by the integral of \(\log(1+e^{-vx})\) gives \(\pi^2/(12v)\). Optimizing \(v\) gives the bound \(\exp(\pi\sqrt{Q/3})\). There are \(O((\log X)^2)\) possible anchors. Consequently the number of such supports, and hence of the integers they represent through \(X\), is at most \(\exp((1+o(1))\sqrt{\log X})\). Adding subset sums from any one fixed finite set preserves density zero. Allowing a target-dependent collection of weights on different scales escapes this counting bound. The multiplicity argument above still leaves the location of \(t+S+u\) short of a prescribed exact target.
