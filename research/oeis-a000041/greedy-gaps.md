# Gaps in local sums of partition weights

Let $w_k=p(k)+2$. These experiments keep each selected family pairwise nondividing, so every subset gives a valid representation of its sum. A gap refers only to sums from the specified family. The larger families below represent every integer inside the reported gaps. Earlier work already covered much larger finite targets. The question here is which selection rule admits a proof for arbitrarily large targets.

## Two registered rules

Desk note 1112881 fixes the reserve at indices 4 through 12, with total weight 283. The global construction scans $k$ upwards from 13 and keeps $w_k$ if it is incomparable under divisibility with the reserve and the previously accepted weights. Through index 450 it selects 252 weights. Those 252 weights alone represent every integer in $[389634,1586150198674678951523]$. An exact subset-sum calculation through index 54 gives $[389634,1367650]$. Every subsequent accepted weight is at most the current interval length and therefore extends it by overlap.

For the local rule take $X=2^e$, $u=\lceil X/(17e)\rceil$. Apply the same scan only to weights in $[u,\min(512u,2X)]$. In the first 32,768 targets starting at $2^{37}$ there are 8,688 holes even after adding the reserve. The local sums alone skip $[137438957553,137438958492]$, 940 integers. The largest reserve shift is 283, which leaves the 657 integers from 137438957836 through 137438958492 uncovered. FLINT partition values and an alternating split of the weights reproduce these gaps, both reachable neighbors and their index witnesses.

Desk note 1116773 freezes that local pool, then adds the first six compatible weights below $u$ in increasing index order, starting at 13 (all eligible weights if fewer than six). Both directions of divisibility are checked against every frozen and newly added weight. This covers the full inclusive dyadic intervals at $e=17,\ldots,26$, the original length-32,768 strips at $e=33,35,37$, and all nine prespecified fresh strips at $e=27,29,31,34,36,38,39,40,41$. At $e=37$, successive additions reduce the 8,688 holes to 3,771, 1,542, 2 and then zero.

## Failure beyond the registered tests

The following additional strips start at $2^e$ and contain 32,768 targets each. Every strip for $42\le e\le54$ passes. At $e=54$ the sixth addition closes the last 1,093 holes.

| $e$ | Missing after six additions | Longest gap | Inclusive endpoints |
|---:|---:|---:|---|
| 55 | 1,994 | 1,004 | 36,028,797,018,991,624 through 36,028,797,018,992,627 |
| 56 | 23,458 | 12,595 | 72,057,594,037,936,249 through 72,057,594,037,948,843 |

The C++ search counts partitions by allowed parts and enumerates local subset sums with sorted tables. An independent Python check uses FLINT for the weights, stores sums of the smallest 21 local weights and searches the remaining choices by depth-first traversal. It checks the total missed count, the first longest gap and both reachable neighbors in each strip.

## How much smaller-weight coverage suffices?

Write the sorted local weights as $v_1,\ldots,v_m$, let $S_j=\sum_{i\le j}v_i$, $S_0=0$, and define $D=\max_{1\le j\le m}(v_j-S_{j-1})$. Suppose compatible smaller weights represent every integer in $[L,R]$. If $R-L+1\ge D$, adjoining the local pool gives every integer in $[L,R+S_m]$. After the first $j-1$ weights the right endpoint is $R+S_{j-1}$. The translate starting at $L+v_j$ joins that interval precisely when $v_j-S_{j-1}\le R-L+1$. Induction gives the claim. For translations of the interval alone the threshold is sharp. When $v_j-S_{j-1}>R-L+1$, sums using only earlier weights reach at most $R+S_{j-1}$, and using any later weight starts at or above $L+v_j$.

Continue the same increasing scan below $u$ beyond six weights. The following sufficient prefixes certify the **entire** interval $[2^e,2^{e+1}]$ at each displayed scale. The prefix size counts additions beyond the original nine. No minimality claim is needed.

| $e$ | Smaller additions | $D$ | Certified smaller-weight interval $[L,R]$ | $R+S_m$ |
|---:|---:|---:|---|---:|
| 37 | 43 | 384276338 | [552, 437996493] | 740387549360 |
| 55 | 106 | 40718063627364 | [540, 41504687897107] | 149917906753192353 |
| 56 | 113 | 92100829728042 | [540, 95089325495157] | 314598531048196156 |

The certificate computes a small prefix by exact subset sums, uses complement symmetry to locate a central interval, and checks every subsequent overlap. With all 123 compatible smaller additions at $e=55$ it gives $[540,150216413346468071]$. With all 130 at $e=56$ it gives $[540,315230230297725845]$.

The remaining antichain question for this approach is whether, for every sufficiently large $e$, a compatible smaller family supplies a block with $L\le2^e$, $R-L+1\ge D$, and $R+S_m\ge2^{e+1}$. The finite checks provide no uniform estimate for that block after exclusions by the local pool. The separate perfect-power conjecture also remains open. These calculations run outside Lean.

## Reproduction

Run from this directory. The first two commands use standard Python. The independent replays require python-flint.

~~~sh
python check_greedy_gaps.py
python check_greedy_gaps.py --repair
python replay_local_gap.py
python replay_repaired_gaps.py
c++ -O3 -std=c++17 check_repair_strips.cpp -o /tmp/a41-strips
/tmp/a41-strips 37 41 $(seq 42 56)
~~~
