# Sharp Gram determinants for prescribed excedance sets

[中文概览](README.md) · [Lean entry point](Sharp.lean) · [Main theorem](Sharp/Attainment.lean) · [Equality cases](Sharp/Equality.lean) · [Verification](VERIFICATION.md)

How small can a **positive** determinant of permutation counts be if we fix the number of words and their maximum Hamming weight? Word lengths are unrestricted. The result below gives the exact value and a test for every equality case.

## From words to determinants

For a binary word $w$ of length $m$, let $E(w)$ count the permutations of $1,\ldots,m+1$ with $\pi(i)>i$ exactly at the positions marked by a 1. Write $v^*$ for the reverse complement of $v$, keeping its width. A canonical word is the empty word $\varepsilon$ or a word starting with 1. Lean encodes these as natural numbers, with 0 for $\varepsilon$. Set

$$
K(u,v)=E(uv^*),\qquad
G(X)=\det\big(K(x_a,x_b)\big)_{a,b=1}^k,\qquad
r=\max_a\operatorname{wt}(x_a).
$$

The maximum must be attained. Repeated words are allowed. Even distinct words can give a singular matrix. For $X=(\varepsilon,1,10)$ the third row is the first plus twice the second.

$$
\begin{pmatrix}1&1&3\\1&3&7\\3&7&17\end{pmatrix}
$$

The [kernel definition](Sharp/Kernel.lean) uses the [permutation count](SequenceProofs/Permutations.lean) and [fixed-width reverse complement](SequenceProofs/MirrorWords.lean). The [pairing](SequenceProofs/AdjointRows.lean) is a theorem about these counts.

## The minimum and how to attain it

Put $d_i=i!(i+1)!$, $D_m=\prod_{i=0}^{m-1}d_i$ with $D_0=1$, and $s_{r,i}=S(r+1,i+1)$ for the Stirling numbers of the second kind. For $k\ge2$ every determinant is a nonnegative integer multiple of $D_k$. If $r<k-1$, every determinant vanishes. Otherwise [`Sharp.factorial_tail`](Sharp/Attainment.lean) gives

$$
\boxed{\displaystyle
\mathcal M_{k,r}=D_{k-1}\sum_{i=k-1}^{r}d_i\,s_{r,i}^{\,2}.}
$$

The formal statement uses `IsLeast`, so it includes existence. One witness is $1^0,1^1,\ldots,1^{k-2},1^r$, where $1^0=\varepsilon$.

| Order $k$ | $r=1$ | $r=2$ | $r=3$ | $r=4$ | $r=5$ |
|---|---:|---:|---:|---:|---:|
| 2 | 2 | 30 | 674 | 25,230 | 1,441,922 |
| 3 | — | 24 | 1,152 | 49,560 | 2,880,000 |
| 4 | — | — | 3,456 | 414,720 | 32,227,200 |

A dash means that the set of positive values is empty. For example, $K(111,111)=E(111000)=675$. Pairing $111$ with $\varepsilon$ gives $1\cdot675-1^2=674$. The [earlier two-word bound](SequenceProofs/GapMinimum.lean) for this weight is $d_3=144$.

### All equality cases

Read a word from left to right, starting at $e_0$. Appending 1 applies $U$, appending 0 applies $L$, and $v_{-1}=0$.

$$
(Uv)_i=v_{i-1}+(i+1)v_i,\qquad
(Lv)_i=(i+1)(v_i+(i+2)v_{i+1}).
$$

Write $T_i(w)$ for the resulting coordinates. A family of $m$ words is **unimodular** here if every weight is below $m$ and the determinant of its row matrix on columns $0,\ldots,m-1$ is $\pm1$.

For any family of $k$ canonical words of maximum weight $r$ the following are necessary and sufficient for equality, up to order.

- If $r=k-1$, the family is unimodular ([`equality_edge`](Sharp/Equality.lean)).
- If $r\ge k$, the family consists of $1^r$ and a unimodular family of $k-1$ words ([`equality_above`](Sharp/Equality.lean)). In particular, every other word has weight at most $k-2$.

Equal weights are possible. The three rows for $11,101,110$ form the matrix

$$
\begin{pmatrix}1&3&1\\3&7&2\\7&12&3\end{pmatrix}
$$

of determinant $-1$, so $G=24$. This criterion tests a given family. A direct description of all unimodular families using only word structure remains a separate question.

For two distinct canonical words with $r\ge2$, the [unique unordered minimizer](Sharp/Pairs.lean) is $\{\varepsilon,1^r\}$, with value $E(1^r0^r)-1$. The [global minimum](SequenceProofs/GapMinimum.lean) over all distinct pairs is 2, attained just at $\{\varepsilon,1\}$ and $\{1,10\}$.

## Why the entire tail appears

1. **Gram factorization.** Let $V_{a,i}=T_i(x_a)$ for $0\le i\le r$ and let $C_i$ be its columns. The pairing gives $V\operatorname{diag}(d_i)V^\top$ for the kernel matrix. [Cauchy–Binet](Sharp/Binet.lean) gives a sum of nonnegative terms. For $I=\{i_0<\cdots<i_{k-1}\}$ we have $i_a\ge a$ and $d_a\mid d_{i_a}$, which proves the divisibility assertion.

$$
G(X)=\sum_{\lvert I\rvert=k}\det(V_I)^2\prod_{i\in I}d_i .
$$

2. **Normalized rows.** A word of weight $h$ has positive support $0,\ldots,h$, and $T_i(1^h)=s_{h,i}$. The [row comparison](Sharp/Envelope.lean) gives $T_i(w)\ge T_h(w)s_{h,i}$. For a canonical word different from $1^h$, the inequality is strict for every $i<h$. Appending 0 at positive weight starts strictness by the splitting bound below. Once such a zero has appeared, the old weight $h$ is at least 1. Appending 1 then carries strictness from coordinate $i$ when $i<h$ and from $h-1$ when $i=h$.

$$
2(h-i)s_{h,i}\le(i+1)(i+2)s_{h,i+1}\qquad(0\le i<h).
$$

3. **A forced family of minors.** Suppose $G(X)>0$. The columns span dimension $k$ and $C_r\ne0$. Choose the largest $j<r$ such that $C_j,C_r$ are independent. [Extend them to a basis](Sharp/Pivots.lean) with $k-2$ more columns. Their indices $J$ must all be below $j$, so $j\ge k-2$. For $i>j$ we have $C_i=\lambda_i C_r$. A row of weight $r$ gives $\lambda_i\ge s_{r,i}$. If the basis minor is $m\ne0$, replacing its last column by $C_i$ gives the minor $\lambda_i m$. These are distinct terms of the sum. Using $m^2\ge1$ and $\prod_{\ell\in J}d_\ell\ge D_{k-2}$ gives the [lower bound](Sharp/Forced.lean)

$$
G(X)\ge D_{k-2}H_j,\qquad H_j=d_j\sum_{i=j+1}^{r}d_i s_{r,i}^2 .
$$

4. **Comparing costs.** Set $B_i=d_i s_{r,i}^2$. The splitting estimate bounds $B_j/B_{j+1}$ by $(j+1)(j+2)/(4(r-j)^2)$. This is less than $j(j+1)-1$ for $2\le j<r$ and for $j=1,r\ge3$. Substituting in $H_j-H_{j-1}$ proves [strict increase](Sharp/Cost.lean) except at $r=2,j=1$, where $H_0=30$ and $H_1=24$.

5. **Exceptional pivot.** Only $k=r=2,j=1$ needs a separate comparison. Write $\delta_{ab}=\det(C_a,C_b)$. Here $\delta_{12}\ne0$ and $G=2\delta_{01}^2+12\delta_{02}^2+24\delta_{12}^2$. If $\delta_{02}\ne0$, this is at least 36. Otherwise $C_0=\lambda C_2$ and positivity of $C_0$ forces both words to have weight 2. They cannot both be $11$, so strict comparison gives $\lambda>1$. Thus $\lvert\delta_{01}\rvert=\lambda\lvert\delta_{12}\rvert>1$ and integrality gives $G\ge32$. [Either case exceeds 30](Sharp/Exceptional.lean).

6. **Equality.** We now have $G\ge D_{k-2}H_{k-2}=\mathcal M_{k,r}$. At the boundary only one square minor occurs. Above the boundary, equality [forces](Sharp/Minimum.lean) $j=k-2$, $\lvert m\rvert=1$ and $\lambda_{r-1}=s_{r,r-1}$. Strict comparison forces each top-weight word to be $1^r$, and independence permits only one. All other rows vanish above column $k-2$. Expanding the basis minor along $C_r$ gives unimodularity of the remaining rows. Conversely, for such a family, the nonzero minors use columns $0,\ldots,k-2$ and one $i\ge k-1$, with absolute value $s_{r,i}$. This gives [attainment](Sharp/Attainment.lean) for every feasible pair of parameters.

## Two related statements

**Recovery.** Fix $a_0=1$ and $a_i>0$. In the operators replace $i+1,i+2$ by $a_i,a_{i+1}$. The [decoder](Sharp/Decoder.lean) and [probe theorems](Sharp/Probes.lean) recover a canonical word of weight at most $r$ from the ratios $T^a_0(w0^j)/T^a_0(w)$ for $0\le j\le r$. Lean clears denominators. With $b_0=1$ and $b_{i+1}=a_i b_i$, the functional $\sum_i(-1)^ib_i v_i$ vanishes after a 1 and returns the preceding first coordinate after a 0. The two updates are injective on finite rows. Pairing with $1^j$ using the weights $b_i b_{i+1}$ gives the probes through a unit lower triangular matrix times an invertible diagonal matrix. The positive-weight extension concerns reconstruction. The sharp determinant theorem uses $a_i=i+1$.

**Smith form.** If all weights are at most $r$ and every $1^j$ for $0\le j\le r$ is present, place these rows first. Their unit lower triangular block has an integer inverse, and the remaining rows can be eliminated over the integers. [`Sharp.smith_form`](Sharp/Smith.lean) formalizes the resulting integral congruence in this order. The nonzero entries $d_0,\ldots,d_r$ form a [divisibility chain](Sharp/Pivots.lean). Additional entries are zero. A simultaneous row and column permutation handles any initial ordering.

## Reproduce the result

Run from the repository root with the pinned toolchain and Python 3.10 or newer. See [CI](.github/workflows/verify.yml) for the targeted dependency cache.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 replay.py --all
python3 verify_gram.py
python3 verify_gram_cycles.py
```

`import Sharp` suffices to use the new theorems. [Audit.lean](Audit.lean) prints selected statements. The export includes all named theorems of both libraries, including private helpers. The two finite checks use different ways to compute the determinants.

- [Word reduction and Bareiss elimination](verify_gram.py) also check the decoder, larger witnesses and seeded examples.
- [Boolean inversion and signed cycle covers](verify_gram_cycles.py) use ordinary power coefficients to test unimodularity. The change to falling factorials has determinant 1.

Both programs accept `--quick`. Their full runs check all 1,148,984 subsets of sizes 2 through 6 among the 32 canonical words of length at most 5. Of these, 908,155 have determinant zero, 240,829 have positive determinant and 1,340 attain the bound for their own $(k,r)$. The Lean proof has no word-length cutoff.

## Prior work and scope

- [Ehrenborg and Steingrímsson](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) give the counting rules. [Corteel, Josuat-Vergès, Prellberg and Rubey, Proposition 2](https://arxiv.org/pdf/0811.4606#page=4) give the matrices underlying the row updates. See also the [pairing notes](PROOFS.md#11-pairing-binary-words).
- [Lecras, Lemma 5](https://oeis.org/A373183/a373183.pdf#page=2) and [He, equations (7) and (11)](https://doi.org/10.5281/zenodo.25120614) give a short alternative to the normalized comparison. If $c_j$ denotes the ordinary coefficient of $Y^{j+1}$, then $T_i=\sum_{j\ge i}c_j s_{j,i}$. The $c_j$ are nonnegative and $c_{h-1}>0$ for a canonical word of weight $h$ containing a zero. See also [Ma and Zhang, Corollary 11](https://doi.org/10.5281/zenodo.24446052). The splitting estimate follows from [Sibuya, equation (3.2)](https://www.ism.ac.jp/editsec/aism/pdf/040_4_0693.pdf#page=6) as well as by the recurrence used in Lean.
- For block counts and the all-ones matrix, compare [Bényi and Hajnal, Theorem 12(ii)](https://arxiv.org/pdf/1602.08684#page=11), [Kaneko, Sakurai and Tsumura, equation (2.9)](https://arxiv.org/pdf/1604.00622#page=6) and [Knuth, page 29](https://cs.stanford.edu/~knuth/papers/poly-Bernoulli.pdf#page=29). For Smith forms in monic polynomial bases see [Miller and Stanton, Theorem 8](https://arxiv.org/pdf/1704.03539#page=15).
- The [earlier project](https://github.com/moonkizuato/lean-binary-excedance/tree/5c44804e3203855cf0f01bb72b48717475162672) already includes the pairing, word recovery at $q=1$, a two-word factorial lower bound and the global two-word minimum. The problem here varies the entire family at fixed order and actual maximum weight. No claim of historical priority is made.

OpenAI Codex assisted with formulating the bound, deriving the proofs, checking related work and writing the Lean, Python and explanatory text under human direction.
