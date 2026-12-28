# What a terminal match alone proves

The [main argument](../output/pdf/word-bases.pdf) on pp. 26–28 permits interior occurrences and proves density one. This note quantifies the weaker test that uses only translated suffixes ending at a cut. All profiles are counted once, with the empty profile included at size zero.

The two tables also use different sufficient tests for finiteness. [directions.csv](../evidence/directions.csv) retains the area criterion on page 25 as a baseline. [packing.csv](../evidence/packing.csv) uses the short-profile criterion of pp. 31 and 46, which includes equal three-row pieces at every height. This changes the finite and unclassified columns. It leaves every count of terminal matches and the limit below unchanged.

## Counting marked pieces

Let $C_n$ be the Catalan numbers and $C=C(z)=1+zC^2$. A nonempty single piece of size $r$ has $i<b_i$ at every position before the last, which is fixed at $r-1$. Deleting the last entry and subtracting one from the rest gives any feasible list of length $r-1$. Thus the generating function of single pieces is $B=zC$.

Take a marker $p$ from [the certificate table](../evidence/rays.csv), of size $j$ and initial weight $a=p_0$. A piece with $n$ entries before this terminal marker has final entries $n+p_i$. Subtract one from each of the first $n$ weights. The possible results are exactly the nondecreasing lists $v$ with

$$
i\le v_i\le n+a-1,\qquad 0\le i<n.
$$

Taking east steps at heights $v_i+1$ gives the paths to $(n,n+a)$ staying weakly above the diagonal. Reflection through the first crossing gives

$$
b(n,a)=\binom{2n+a}{n}-\binom{2n+a}{n-1}=[z^n]C^{a+1},
$$

where the second term vanishes at $n=0$. For the last identity, split a path just before and after each last rise from level $i$ to $i+1$ for $0\le i<a$, using height minus horizontal position as the level. This leaves $a+1$ successive Dyck paths.

The 47 markers are pairwise distinct and none is a translated proper suffix of another. This is checked from the data. A single piece has at most one terminal match. Hence the generating functions for marked single pieces and arbitrary sequences of unmarked pieces are

$$
S(z)=\sum_p z^{|p|}C^{p_0+1},\qquad U(z)=\frac{1}{1-zC+S(z)}.
$$

The [finite table](../evidence/directions.csv) uses $C_n-[z^n]U(z)$ in its column `infinite_bound`. The columns for single pieces have a different denominator.

## Limiting proportion without a transfer theorem

At $z=1/4$ the series $C$ sums to two by the quadratic equation and monotone convergence from below. Put

$$
A=\sum_p 4^{-|p|}2^{p_0+1}=\frac{16963}{131072},\qquad
D=\sum_p 4^{-|p|}(p_0+1)2^{p_0}=\frac{262141}{1048576}.
$$

For fixed $a$, dividing the ballot formula by $C_n$ gives

$$
\frac{b(n,a)}{C_n}
=\frac{(a+1)(n+1)}{n+a+1}
\prod_{i=1}^{a}\frac{2n+i}{n+i}
\longrightarrow(a+1)2^a .
$$

Also $C_{n-j}/C_n\to4^{-j}$ for each fixed $j$. Thus the number of unmarked single pieces of size $n$ divided by $C_n$ tends to $1/4-D$.

For fixed $k$ and $n>2k$ there is at most one piece of size $n-k$. The fraction of all profiles with such a piece tends to $4^{-k-1}[z^k]C^2$, counting the two arbitrary lists on its sides. Summing these limiting masses for all $k\ge0$ gives $C(1/4)^2/4=1$. This also controls both tails. For any fixed cutoff $K$, the proportion omitted from the counts for $0\le k\le K$ tends to one minus the corresponding partial sum. This tends to zero as $K$ increases.

For an avoiding profile the large piece must be unmarked and both side lists must avoid markers. The same decomposition, dominated by the preceding tail, gives the limiting fraction $(1/4-D)U(1/4)^2$ for avoiders. Therefore the fraction certified infinite by terminal matches tends to

$$
1-\frac{1/4-D}{(1/2+A)^2}
=\frac{6806035849}{6806085001}
=0.999992778227\ldots .
$$

This limit describes one sufficient test. The actual fraction of profiles with infinite fibers tends to one by Theorem 24, whose proof needs only the single uniform marker of size five. Neither number classifies any one profile left unmarked.

## First difference between the two tests

At size twelve take $(2,3,3,5,5,7,7,9,9,11,11,11)$. It is a single piece. The reduced final eleven entries are the exception of Proposition 23. Dropping either occurrence of 3 instead of the initial 2 leaves a translate by one of the marker $(1,2,4,4,6,6,8,8,10,10,10)$. The unused slot is zero, with assigned weight three, so its filler code is 14. This is the single additional certified profile of size twelve in [the interior table](../evidence/packing.csv).
