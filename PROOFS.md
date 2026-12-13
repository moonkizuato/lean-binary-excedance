# Binary masks, excedance sets and a padding correction

The formulas are grouped by proof method. The Lean files start from the literal finite permutation count and the two polynomial recursions. [Audit.lean](Audit.lean) lists the public conclusions. All finite differences below are forward differences.

## 1. The permutation count

Let $S(n)$ be the set of positions of the ones in the binary expansion of $n$, numbered from the right starting at zero. Write $w(n)=\#S(n)$ and $\ell(n)$ for its width, taking $\ell(0)=0$. For $n<2^r$, take permutations of $1,\ldots,r+1$. An index $i\in S(n)$ prescribes a strict excedance at the one-based position $r-i$. The last position cannot be an excedance. Write $E(n)$ for the number with exactly that set and $A(n)$ for the number whose set is contained in it.

Under reversal of both the domain and the range, a prescribed excedance becomes a drop at zero-based slot $i+1$. Insert a minimum into a permutation of the smaller alphabet, shifting every old label and slot up by one. The preimage of the minimum is either new slot 0, or an allowed slot $i+1$. In the latter case the displaced image goes to slot 0. Deleting the minimum reverses this operation. The old slot displaced by the insertion was unrestricted whenever this could make a difference. There are precisely $1+w(n)$ choices, so

$$
A(0)=1,\qquad A(n)=(1+w(n))A(\lfloor n/2\rfloor).
$$

This is A284005 with $A(1)=2$. In [Permutations.lean](SequenceProofs/Permutations.lean) the equivalence `insertMin` is built from the standard decomposition of a permutation of a finite ordinal.

Partitioning by the actual drops gives $A(n)=\sum_{S(j)\subseteq S(n)} E(j)$. Lucas's theorem at the prime 2 identifies these submasks with the odd binomial coefficients. Boolean inclusion-exclusion gives the inverse. In particular

$$
A(n)=\sum_{j=0}^n \left(\binom nj\bmod 2\right) E(j),\qquad
E(n)=\sum_{j=0}^n (-1)^{w(n)-w(j)}\left(\binom nj\bmod 2\right) A(j).
$$

In the second sum only submasks contribute, and for those the exponent is nonnegative. The proof works at a common width $r$ first. The width independence used to identify every term with its canonical value follows from the next construction.

## 2. The leading digit

For $S\subseteq\{0,\ldots,r-1\}$ define

$$
P_r(S,z)=\prod_{i=0}^{r-1}\left(z+\#\{j\in S\mid i\le j\}\right),\qquad
F_r(S,z)=\sum_{T\subseteq S}(-1)^{\#S-\#T}P_r(T,z).
$$

At $z=1$ the first counts permitted drops and the second counts exact drops. Two operators act on functions of $z$,

$$
Xf(z)=zf(z),\qquad Df(z)=(z+1)f(z+1)-zf(z).
$$

Prepending 0 acts by $X$ and prepending 1 acts by $D$. The first rule follows by singling out the new factor in the product. The second follows by splitting submasks according to whether the new highest position is retained. Prepending zeros therefore has no effect at 1. This proves `width_independent`, including $n=0$.

Let $h=n-2^{\lfloor\log_2 n\rfloor}$ for $n>0$ and $g=\ell(n)-1-\ell(h)$. Removing the initial 1 and the next $g$ zeros gives the row recursion of A357990,

$$
H(0,z)=1,\qquad H(n,z)=(z+1)^{g+1}H(h,z+1)-z^{g+1}H(h,z).
$$

Thus $H(n,z)=F_{\ell(n)}(S(n),z)$ for each integer $z$, in particular $H(n,1)=E(n)$. This is A329369 Formula 3.

For $Z=\{0,\ldots,r-1\}\setminus S$, the commutation rule $DX=XD+D+X$ yields

$$
D F_r(S,z)=(1+\#Z)F_r(S,z)+\sum_{i\in Z} F_r(S\cup\{i\},z).
$$

Induct on the width. A leading one applies $D$ to the shorter identity. A leading zero contributes precisely the extra $D+X$ term. [ZeroBits.lean](SequenceProofs/ZeroBits.lean) evaluates this at 1 and recovers the literal floor-and-remainder summand of A329369 Formula 2. Since each summand is nonnegative and the first one is positive for $z>0$, induction also proves positivity of $H$.

## 3. The trailing digit and a change of basis

The submask sum can be used as a functional on integer-valued functions,

$$
L_n(f)=\sum_{T\subseteq S(n)}(-1)^{w(n)-\#T}A\left(\sum_{j\in T}2^j\right) f(1+\#T).
$$

We have $L_0(f)=f(1)$ and $L_n(1)=E(n)$. Separating the last bit gives $L_{2n}(f)=L_n(Xf)$ and $L_{2n+1}(f)=L_n(Df)$. Hence, for $M(n,j)=E(2^j(2n+1))$,

$$
M(n,j)=L_n\big((z+1)^{j+1}-z^{j+1}\big).
$$

Take $B_k(z)=(z-1)\cdots(z-k)$ and $B_0=1$. Then

$$
XB_k=B_{k+1}+(k+1)B_k,\qquad
DB_{k+1}=(k+2)B_{k+1}+(k+1)(k+2)B_k.
$$

These identities prove $L_n(B_k)=k!(k+1)!\,V(n,k)$ by induction, starting with $V(0,k)=[k=0]$ and reading the binary word using

$$
\begin{aligned}
V(2n+1,0)&=V(n,0),\\
V(2n+1,k+1)&=V(n,k)+(k+2)V(n,k+1),\\
V(2n,k)&=(k+1)V(2n+1,k+1).
\end{aligned}
$$

All updates use natural numbers. They give $V(n,0)=E(n)$, $V(n,k)=0$ for $k>w(n)$ and $V(n,w(n))=A(n)/(w(n)+1)!$, with exact division. At the words consisting of $r$ ones, $V(2^r-1,k)$ is the Stirling number of the second kind $S(r+1,k+1)$.

The auxiliary array $c$ in A329369 Formula 9 and A379817 reads the finite row $V$ in the reverse order. Its column 0 is A341392. The natural odd update at parent 0 gives $c(1,1)=1$ and $c(1,j)=0$ for $j>1$. If both updates are restricted to positive parents, these values need to be specified. [Boundary.lean](SequenceProofs/Boundary.lean) proves equivalence of the missing first row with each claimed identity under those weaker axioms, and constructs a countermodel to the implication from the weaker rules alone.

## 4. Interpolation and A379817

Write $s(a,b)$ for the **signed** Stirling numbers of the first kind. Subtract the expansions of $B_{k+1}$ at $z+1$ and $z$. The constant terms cancel and the difference is $(k+1)B_k(z)$. Applying $L_n$ proves the identity

$$
\boxed{\displaystyle\sum_{j=0}^k s(k+2,j+2)\,M(n,j)=((k+1)!)^2 V(n,k).}
$$

This is also the general version of A329369 Formula 9, with negative column indices in the reversed array interpreted as zero.

Consider the infinite matrix $B_{ij}=M(2^i-1,j)$ with $i,j$ starting at 0. In the original system these are row $i+1$ and column $j+1$. The following column operation gives a new entry $((k+1)!)^2 S(i+1,k+1)$,

$$
B_{\bullet k}\longmapsto B_{\bullet k}+\sum_{j<k}s(k+2,j+2)B_{\bullet j},
$$

using the original earlier columns. Each transformed column vanishes above the diagonal and has a nonzero diagonal entry. [Interpolation.lean](SequenceProofs/Interpolation.lean) proves a trivial kernel for every leading block by induction. Consequently the unique coefficients over $\mathbb Q$ are $R(k,j)=-s(k+2,j+1)$ in the original one-based indexing.

The residual in the definition of A379817 now equals $((k+1)!)^2 V(n,k)$. Substitution of $n=2^k-1$ gives the exact denominator. Division yields $V(n,k)$, proving both the all-ones row formula and the reversed-column rule. The rational denominator is proved nonzero before cancellation.

## 5. A373183 and the missing leading zeros

Let $R_0(x)=x$, and process bits from the left with $p\mapsto xp$ for 1 and $\delta p=x(p(x+1)-p(x))$ for 0. For a generalized initial polynomial $P_k(x)=x(x+1)\cdots(x+k-1)$, call the result $U(n,k)$. Here $U(n,1)=R_n$. The identities

$$
\delta P_k=kP_k,\qquad xP_k=P_{k+1}-kP_k
$$

show that $U(n,k)=(k+1)^gU(h,k+1)-k^{g+1}U(h,k)$ for $n>0$. Coefficient extraction gives the reversed recurrence $d$ of Formulas 4 and 6. In particular

$$
[x^i]U(n,k)=d(n,k,w(n)+k+1-i),\qquad U(n,k)(1)=k!\,H(n,k).
$$

The coefficient identity is for $i>0$, with zero beyond the degree. The leading coefficient of $R_n$ is A341392. The first possible degree of $U(n,k)$ for $k>0$ is bounded below by $1+v_2(n+1)$ because each trailing one gives a factor of $x$.

**Formula 5.** With $a=1+v_2(n+1)$ and $b=w(n)+k$, the printed sum is

$$
L=\sum_{i=a}^{b}d(n,k,b+1-i)\,E(2^m(2^{i-1}-1)+q).
$$

For $q<2^m$, append exactly $m$ bits of $q$ to $U(n,k)$. Acting on $x^i$ and then evaluating at 1 gives the $E$ term, since $R_{2^{i-1}-1}=x^i$. By linearity this evaluates the entire sum. There are $u=\ell(n)+m-\ell(2^mn+q)$ extra leading zeros relative to the shortest word. Each one multiplies the starting polynomial by $k$. Thus

$$
L=k^u k!\,H(2^mn+q,k).
$$

For positive $k$, strict positivity of $H$ makes the uncorrected formula equivalent to $k=1$ or $u=0$. In the no-carry range this is equivalent to $k=1$ or $n>0$ or $\ell(q)=m$. Two separate obstructions occur outside the valid cases.

| Inputs $(n,k,m,q)$ | Printed left side | Printed right side | Failure |
|---|---|---|---|
| $(0,k,1,0)$ | $k\cdot k!$ | $k!$ | Every $k>1$, even with $q<2^m$ |
| $(2,k,0,1)$ | $(3k(k+1)+1)k!$ | $k!$ | Every $k>0$, even with a positive prefix |

For the second family $E(2^r)=2^{r+1}-1$, so the sum is $U(2,k)(2)-U(2,k)(1)$. Substitute $U(2,k)=\delta(xP_k)$ and evaluate the rising factorial at 1, 2 and 3. The resulting difference is the left entry in the second row. Since $H(3,k)=1$, the right entry follows. The Lean classification makes no claim of necessity for arbitrary suffixes that carry.

## 6. A373183 Formula 9

Write $T(n,q)=[x^q]R_n$ and $K(r,q)=[x^q]\delta(x^r)$. In the range $1\le q\le r$, $K(r,q)=\binom r{q-1}$, and it vanishes elsewhere. The missing highest power introduces a diagonal correction in Pascal's rule,

$$
K(r+1,q+1)=K(r,q+1)+K(r,q)+[q=r].
$$

With $w=w(k)$, the source's auxiliary array has the closed form

$$
e(n,k,q)=\sum_{j=0}^w T(2k,j+1)\,K(\max(0,n+j-w),q).
$$

The diagonal term supplies exactly the extra summand in the source recursion, including $e(1,k,1)=T(2k,w+1)$. At $n=m+w+1$ this is the coefficient of $x^q$ in $\delta(x^m R_{2k})$. The binary word for its index is obtained by appending $m$ ones and then one zero to $2k$, giving $2^{m+1}(2k+1)-2$. The case $k=m=0$ uses $\delta(x)=x$. See [the polynomial kernel](SequenceProofs/RowPolynomial.lean) and [the closed form](SequenceProofs/A373183.lean).

## Sources and scope

- The source snapshot is the [OEIS Foundation Git export of 2026-12-13](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7). Entries and contributed statements are credited to their authors under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The notation, zero-based matrix indices, proofs and counterexamples have been developed here for Lean.
- Antti Karttunen's [A284005](https://oeis.org/A284005) and Mikhail Kurkov's [A329369](https://oeis.org/A329369), [A341392](https://oeis.org/A341392), [A357990](https://oeis.org/A357990), [A379817](https://oeis.org/A379817) and [A373183](https://oeis.org/A373183) supply the definitions and conjectures. Formula numbers refer to each entry's formula section. The inverse transform appears among the comments of A329369.
- R. Ehrenborg and E. Steingrímsson, [The Excedance Set of a Permutation](https://doi.org/10.1006/aama.1999.0671), *Advances in Applied Mathematics* 24 (2000), 284–299. Their Lemma 6.1 and Theorem 6.3 give the classical restricted-count and inclusion-exclusion background. The binary transform is closely related to these results. The [author's PDF](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) is available online.
- The 2019 [lower-bit recurrence](https://www.trureturing.org/research/oeis-a284005-kurkov-lower-bit-recurrence/) and the April 2023 [two-parameter binomial identity](https://www.trureturing.org/research/oeis-a284005-kurkov-weight-product-binomial/) for A284005 have existing formalizations. They differ from the March 2023 transform treated here.
- The [rook interpretation](https://mathoverflow.net/questions/408765/) is a related problem. This project starts with strict excedances. The [reversed-coefficient problem](https://mathoverflow.net/questions/473119/) also has an [existing Lean result](https://lefttosolve.com/p/mo-473119). The $k=1$ no-carry formula is related to Julien Lecras's [work on A373183 Formula 2](https://oeis.org/A373183/a373183.pdf). The additional padding factor matters for general $k$.
- A [prior A379817 formalization record](https://lefttosolve.com/p/oeis-a379817) labels its translation as misstated. The present [system](SequenceProofs/Interpolation.lean) and [normalization](SequenceProofs/A379817.lean) are explicit, including uniqueness and a positive pivot.

The search covered OEIS, the cited articles and accessible records of related formalizations. A conjecture label can outlive a proof. No assertion of global novelty or publication priority is made. This is an AI-assisted formalization, and the translation of each problem should be reviewed alongside its source.
