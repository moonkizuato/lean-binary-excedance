# Binary masks, excedance sets and a padding correction

[English overview](README_EN.md) · [中文首页](README.md) · [Module guide](SequenceProofs/README.md)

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

## 7. A shared expansion for the block sums

For $s,g\geq 0$ let $D_i(x,g)=\sum_{j=0}^i(-1)^j\binom ij(x-j)^g$. Define polynomials $P_{s,k}$ with $P_{0,0}=X$, zero outside $0\leq k\leq s$, by

$$
P_{s+1,k}=(k+1)P_{s,k}+(X+s+1-k)P_{s,k-1}.
$$

Thus $P_{s,0}=X$ and $P_{s,s}=X^{s+1}$. Coefficient extraction gives the Eulerian level recurrence for $W(n,k,m)=[X^m]P_{n+m-1,k+m-1}$ at every $m\geq1$. In particular $L(s,k,q)=[X^{q+1}]P_{s,k}=W(s-q,k-q,q+1)$ when $q\leq k\leq s$. This includes the term $L(s,s,q)=[q=s]$ that A329369 (8) uses beyond the printed range of the definition of $L$. The level before $m=1$ is taken to be zero.

The polynomial recurrence and the product rule for $\delta$ give

$$
\delta P_{s,k}=(k+1)P_{s,k}+(s-k+1)P_{s,k-1}.
$$

The second term vanishes at $k=0$. On the other hand
$D_i(x,g+1)=(x-i)D_i(x,g)+iD_{i-1}(x,g)$ for positive $i$, and $D_0(x,g)=x^g$. Induction on $g$ now yields the common identity

$$
\boxed{\displaystyle \delta^g X^{s+1}=\sum_{i=0}^{s}D_i(s+1,g)P_{s,s-i}.}
$$

**A373183 (3).** Write the binary word as $s$ ones, $g$ zeros and the shortest word for $t$. A word consisting only of ones is a base case. For every other positive word the first two runs have positive lengths. Complementing its bits in its own width removes the first run of ones when the result is written without padding. Complementing again in the new width leaves $t$. This recovers the parameters [A090996](https://oeis.org/A090996), [A279209](https://oeis.org/A279209) and [A087734](https://oeis.org/A087734) in the non-base cases. [RunLengths](SequenceProofs/RunLengths.lean) proves both directions.

Apply the linear action of the suffix $t$ to the boxed identity. Each $X^{q+1}$ becomes $R_{2^{\ell(t)}(2^q-1)+t}$. The action on $P_{s,k}$ is exactly the auxiliary polynomial in the source. Every new index is strictly smaller than the original because the nonempty zero run has been removed and $q\le s$. Strong induction gives uniqueness of the prescribed sequence, with $R$ as an explicit solution.

**Which diagonal?** The source specifies the recurrence for $k<n$, but the last update needs $W(n-1,n-1,m)$. The four referenced Eulerian triangles have right edge zero in positive rows. [LevelBoundary](SequenceProofs/LevelBoundary.lean) proves that, with the other rules fixed, this choice for every level is necessary and sufficient for the block identity. Indeed at $g=1,t=0$ only the first two differences survive. Their coefficients determine $W(n+1,n,m)$ for all $n,m$. The interior recursion then forces each positive diagonal value because its multiplier is nonzero.

**A329369 (8).** Move $n$ final ones across the functional of section 3. If $p$ is any polynomial, the odd update gives
$L_{2^n(2k+1)-1}(p)=L_k(\delta^n(Xp))$ by induction. Set $p=X^m$ and apply the boxed identity with $s=m,g=n$. The value of $L_k(X^{q+1})$ is $E(2^{q+1}k)$. Expanding both $D$ and $P$ produces the literal triple sum, including the endpoint $i=m$. This works at $n=0$ as well.

## 8. The extended Stirling array and the one missing bit

Use the rising factorials from section 5. Let $B(0,i)=[i=1]$ and $B(n,0)=0$, and update positive columns by

$$
B(2n,i)=iB(n,i),\qquad B(2n+1,i)=iB(n,i)+B(n,i-1).
$$

Write $J(n,i)=B(2n+1,i)$. Then $J(2n,i+1)+B(n,i)=(i+1)J(n,i+1)$, and
$J(2n,i)+J(n,i)=i(J(n,i)+B(n,i))$. This proves exact divisibility in the even rule of [A358612](https://oeis.org/A358612). Induction on the row, then on the column, proves uniqueness of the integer solution to the denominator-cleared rules. Its right edge is A341392. If $n=2^g(2h+1)>0$, then $B(n,i)=i^gJ(h,i)$, so the source's trailing-zero formula follows. The rules for $h$ in [A025480](https://oeis.org/A025480) give $h=\mathrm{A025480}(n-1)$.

The two identities for $P_i$ in section 5 give a basis expansion by induction on the bits. Here $P_i$ denotes the rising factorial, distinct from the two-index block polynomials in section 7.

$$
R_{2^m(2k+1)}(X)=\sum_{i=1}^{w(k)+2}(-1)^{w(k)+2-i}J(k,i)i^m P_i(X).
$$

At $X=1$ this proves both A329369 (4) and the factorial sum in A358612. Taking coefficient $q$ gives A373183 (8), since $[X^q]P_i=|s(i,q)|$. With $m=0$ use $R_{2k+1}=XR_k$ and reverse the finite interval to obtain A373183 (7). When the original exponent of $-1$ may be negative we use a nonnegative exponent of the same parity, e.g. $w(k)+q$ for $w(k)-q$.

**A329369 (5).** Delete the bit at position $p$ of a word of $n$ ones, replacing that one by zero. The initial run gives the ordinary second-kind Stirling column $S(n-p,r)$. The zero multiplies that entry by $r$. Appending $p$ ones applies the operator $Uf(i)=if(i)+f(i-1)$ exactly $p$ times. For $f(0)=0$ extend $f$ by zero to negative indices. The backward-difference recurrence in section 7 gives

$$
U^p f(i)=\sum_{j=0}^p \frac{D_j(i,p)}{j!}f(i-j).
$$

Apply this formula to $f(r)=rS(n-p,r)$. Split $i-j=(i-p+1)+(p-j-1)$. The first part contributes $(i-p+1)S(n,i)$. In the second part the term at $j=p$ is $-S(n-p,i-p)$ and the term at $p-1$ vanishes. This leaves exactly the printed inner sum. [OneHole](SequenceProofs/OneHole.lean) carries out the divisions in $\mathbb Q$ and proves the result for every $0<p<n$, including deletion of the leading bit.

**Simplification for [MathOverflow 434911](https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1).** Put $Yf(i)=f(i-1)$ with the same zero extension. Omitting the transition $Y$ from a Stirling update removes $U^pYf$ from the all-ones result, where $f(i)=S(n-p,i)$. Since $UY=Y(U+I)$, the new coefficient is

$$
S(n+1,i)-\sum_{j=0}^p\binom pj S(n-p+j,i-1).
$$

[SingleGapFormula](SequenceProofs/SingleGapFormula.lean) proves that this subtraction is nonnegative and that the two coefficients agree before the outer sum. The simplified evaluation holds even for $p=0$. [MO434911](SequenceProofs/MO434911.lean) proves existence of a model, uniqueness of the count under the original recurrence, and the two evaluations for arbitrary sequences satisfying it. The [worked example](MO434911.md) gives both the original argument and its simplification in Chinese.

## 9. Which exponents survive in A329369 (10)?

Replace the edge value $A341392(n)$ by $A341392(n)X^n$, using the first row identified in section 3. Put $Z(n)=\ell(n)-w(n)$ and let $p_k$ be the value of the first $k$ bits, including $p_0=0$. The resulting diagonal polynomial has exactly the expansion

$$
b(n,w(n))=\sum_{k=0}^{Z(n)} c(n,k)X^{p_k},\qquad c(n,k)\in\mathbb Z_{>0}.
$$

To see why, start in the forward table $V$ of section 3 at the $k$-bit prefix. Keep only its last entry and apply the remaining digit operations. Let $M(n,k)$ be the value that arrives in column zero. Set it to zero for $k>\ell(n)$. Retaining only the paths that first leave the edge at the next step gives $c(n,k)=M(n,k)-M(n,k+1)$. [TaggedRows](SequenceProofs/TaggedRows.lean) proves this by checking the polynomial updates in every column, including the replacement on the edge itself. [TaggedAux](SequenceProofs/TaggedAux.lean) proves uniqueness, identifies each coefficient, and proves the exact support.

For $n>0$ remove the initial one to get $h$ and $g$ as in section 2. The one-step split in [SeedSplit](SequenceProofs/SeedSplit.lean) gives

$$
c(n,k)=\left(\prod_{r=1}^k\left(1+\frac{1}{w(p_r)}\right)\right) M(h,\max(0,k-g)).
$$

The split is an identity between column vectors. For a nonempty prefix $u$ and the prefix $v$ with its leading one removed, the multiplier is $(w(u)+1)A341392(u)/A341392(v)$. Cancelling the factorials in the edge identity of section 3 turns this into $A(u)/A(v)$, giving the product. Each prefix used in the product is positive.

Since $Z(n)=Z(h)+g$, induction gives vanishing above $Z(n)$ and strict positivity up to that endpoint. The prefix values increase strictly. Telescoping the tail recovers the sum in the source and the total $M(n,0)=E(n)$. For $n=12$ the powers are $0,1,3$ and the polynomial is $7+12X+12X^3$.

## 10. Rook visits, Eulerian numbers and short recurrences

**A329369, Comment 1.** Number the cells from the right, starting at zero. A chronological visit list has a descent top at each cell followed by a smaller cell. Insert a new minimum 0 at the start when its preimage is 0 in the permutation construction of section 1. Otherwise insert it immediately after the cell bearing that preimage label, having shifted every old label by one beforehand. The predecessor of zero recovers the choice and erasing zero recovers the old list. The list map is injective and both finite sets have the same factorial cardinality. The set of descent tops changes exactly as the permutation's set of strict drops. Equality with the one-bits of $2n$ therefore enforces the two move directions and the white final cell. This proves the count for every admissible width, with a single white cell in the canonical empty-word case.

**A329369, Formulas 1 and 7.** The test-function identity of section 3 can also be summed over masks compressed to the $w(n)$ occupied positions. At an even step the product gains the factor $1+w(j)$, and at an odd step it also shifts $j$ right by one. Pairing the two parities gives [the compressed form](SequenceProofs/Compressed.lean) and its equality with the inverse transform. To sum $E$ over a fixed weight, apply the leading-bit identity from section 2. A set of size $k+1$ is obtained by adding one marked bit to a size-$k$ set in exactly $k+1$ ways. This gives the Eulerian recurrence with the indexing of [A008292](https://oeis.org/A008292).

**A373183, Formulas 1 and 2.** The commutator $\delta(Xp)=Xp+\delta p+X\delta p$ proves the three-term rule at an odd index. Applying $\delta$ successively accounts for its trailing zeros. The corrected second formula follows from section 5 with $k=1$. The unrestricted version in A329369 (6) fails already at $n=2,m=0,q=1$, where the proposed equality reads $1=7$.

## 11. Pairing binary words

For the minimum positive Gram determinant at fixed order and maximum Hamming weight, see the [sharp bound, witnesses and equality cases](SHARP.md).

Keep $E,A,w,\ell,V$ from sections 1–4. In particular $V(n,j)$ equals the independently defined entry of [A379817](https://oeis.org/A379817). Let $D_s(t)$ read exactly the low $s$ bits of $t$ in reverse order and interchange 0 and 1. The width matters, since $D_2(0)=3$ whereas $D_0(0)=0$. This operation is an involution on the integers in $[0,2^s)$. Define $x\star y=2^{\ell(y)}x+D_{\ell(y)}(y)$.

### Moving a suffix from one row to another

With $d_i=i!(i+1)!$ the digit operations of section 3 are adjoints for the pairing $\langle u,v\rangle=\sum_i d_i u_i v_i$. The diagonal terms agree, and the off-diagonal terms agree because $d_{i+1}=(i+1)(i+2)d_i$. Moving all the digits of a suffix to the other row reverses their order and exchanges the two operations. The empty word has row $(1,0,\ldots)$. Thus

$$
E(x\star y)=\sum_{i\ge0}d_i V(x,i)V(y,i).
$$

The sum terminates at the shorter of the two row lengths. [AdjointRows](SequenceProofs/AdjointRows.lean) proves the finite version including the truncation term. For example, $2\star3=8$, and the rows $(3,2)$ and $(1,3,1)$ give $E(8)=3+2\cdot2\cdot3=15$.

A row still identifies its input after division by its first entry. Indeed, $V(n,0)$ is odd and $V(n,1)\equiv n\pmod2$. If two normalized rows agree, cross-multiplication preserves the parity test on column 1. The last digits therefore coincide. The odd update can be inverted from left to right. The even update can be inverted from the zero tail backwards. This strips one digit while preserving proportionality. If a row has no positive column after column zero, its weight is zero. See [RowRecovery](SequenceProofs/RowRecovery.lean).

Write $G=E(x\star x)E(y\star y)-E(x\star y)^2$. Expanding gives

$$
G=\sum_{i<j}d_i d_j\big(V(x,i)V(y,j)-V(x,j)V(y,i)\big)^2.
$$

For $x\ne y$ put $r=\max(w(x),w(y))$. The column at $r$ is nonzero. If all its minors vanished, the rows would be proportional. At least one integer minor therefore has magnitude at least 1, giving $G\ge r!(r+1)!$. For $G=2$ both weights are at most 1. A positive input of that weight is a power of two with row $(2n-1,n)$. Substituting these rows and the empty row gives exactly the unordered pairs $\{0,1\}$ and $\{1,2\}$. See [SpliceGap](SequenceProofs/SpliceGap.lean) and [GapMinimum](SequenceProofs/GapMinimum.lean).

### A coefficient, its common divisor and its sum

Let $P_n(X)=b(n,w(n))$ be the polynomial of section 9. Choose a positive prefix $q$, put $p=\lfloor q/2\rfloor$, $h=w(q)$, and append a suffix $0\le t<2^s$. Then

$$
C_t=[X^p]P_{2^s q+t}(X)=A(p)\,h!\,V(D_s(t),h-1).
$$

To see this, in the definition of $M(n,k)$ in section 9 retain the last entry of a prefix $u$. Pairing with the reversed and complemented remainder $y$ turns that entry into $A(u)w(u)!\,V(y,w(u))$, using the edge identity from section 3. Take the difference of these contributions at $u=p,q$. In the two cases $q=2p$ and $q=2p+1$, the digit update gives the same product above. [TagFactor](SequenceProofs/TagFactor.lean) also handles cuts beyond the support.

If $s<h-1$ every coefficient in this block vanishes. Otherwise their greatest common divisor is $A(p)h!$, attained at $t=D_s(2^{h-1}-1)$ by the all-ones Stirling row. Splitting into odd and even inputs and using Pascal's identity gives the column total on the left below. The involution on suffixes then gives the sum on the right.

$$
k!\sum_{u<2^s}V(u,k)=s!\binom{s+1}{k+1},
\qquad
\sum_{t<2^s} C_t=(s+1)!\binom{s}{h-1}A(p).
$$

For $q=3,s=2$, the four values $12,4,8,0$ have greatest common divisor 4 and sum 24. See [PrefixDivisor](SequenceProofs/PrefixDivisor.lean) and [ColumnTotals](SequenceProofs/ColumnTotals.lean).

### Two log-concavity statements

For $1\le j\le w(n)$ we have $jV(n,j)^2>(j+1)V(n,j-1)V(n,j+1)$. To prove it, rescale the row by $j!$, multiply each entry by $j+1$, and add adjacent entries with zero padding on the left. This produces the next odd rescaled row. Removing its first entry gives the even rescaled row. Each step preserves the required strict log-concavity and positive support, as shown in [RowShape](SequenceProofs/RowShape.lean).

For $n>0$ let $g$ count the zeros immediately following the first 1, and let $u$ be the result of clearing that 1. The ordered **nonzero** coefficients from section 9 satisfy

$$
c(n,j)=2^j E(u)\quad(0\le j\le g),\qquad
c(n,j)^2\ge c(n,j-1)c(n,j+1)\quad(1\le j\le Z(n)),
$$

with equality in the inequality precisely when $j<g$. As usual the next entry after the last coefficient is zero. In the product of section 9, the prefix ratios are nonincreasing. The other factor is a tail sum of a shorter log-concave row. After the initial constant segment its successive ratios decrease strictly. [TagShape](SequenceProofs/TagShape.lean) proves the equality criterion by induction.

The first descent or tie occurs at or after $g$. There can only be a single peak or two adjacent maxima. [TagTies](SequenceProofs/TagTies.lean) gives two infinite families with a tie at indices $\ell(q)-1,\ell(q)$, namely $4q$ for $w(q)=2$ and $256q+70$ for $w(q)=3$. For the second family $D_7(70)=78$, and columns 1 and 2 of row 78 both equal 870. See also the [worked examples in Chinese](MIRROR.md).

## 12. Two corrections to A380971

This section uses fresh notation for a different triangle. The [original entry](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380971.seq#L5-L9) defines $T(n,j)=[X^j]R_n$ by $R_0=0$, $R_{2n+1}=XR_n$, and, for $n>0$ with $r=w(n)$,

$$
R_{2n}=rX\big((X+1)^r-X^r\big)+\sum_{j=1}^r jT(n,j)X^j.
$$

Write $b(n)=B(n,w(n))$ for [A380944](https://oeis.org/A380944), with $B(n,0)=1$ and $B(0,j)=0$ for $j>0$. For $j>0$ the odd rule is Pascal addition, $B(2n+1,j)=B(n,j)+B(n,j-1)$. The even rule for $n>0$ multiplies that sum by $w(n)-j+1$. [SourcePolynomials](SequenceProofs/SourcePolynomials.lean) proves existence, uniqueness and identification of the coefficients. Consequently [the two final statements](SequenceProofs/A380971.lean) hold for every solution of the source recurrences.

### First formula

Set $r=w(k)$. For all $m,k\ge0$ the corrected identity is

$$
b(2^m(2k+1))=b(2^m(2^{r+1}-1))
+\sum_{j=1}^{r}(j+1)^m T(k,j)(-1)^{r-j}.
$$

The printed formula uses $2^r-1$ in the reference term. For $m=k=1$ the sum vanishes and the two printed sides are $b(6)=3$ and $b(2)=2$. The [earlier public disproof](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380971.lean) uses $m=1,k=0$.

Reverse the auxiliary row as $U(n,j)=B(n,w(n)-j)$, with zeros past its end, and put $D(n,i)=(-1)^{w(n)+i+1}T(n,i+1)$. The digit recurrences give

$$
U(n,j)=\binom{w(n)}j+\sum_{i=0}^{w(n)-1}D(n,i)\binom ij.
$$

Appending a zero applies $(j+1)(U(n,j)+U(n,j+1))$, with $w(n)$ subtracted at the top index $j=w(n)$. Subtracting the reference row of **the same weight** cancels that boundary term. Each binomial column in the expansion acquires a multiplier $i+1$ since $(j+1)(\binom ij+\binom i{j+1})=(i+1)\binom ij$. Iterate $m$ times, start at $2k+1$ and take column zero. This yields the corrected formula. See [SignedCoordinates](SequenceProofs/SignedCoordinates.lean) and [ShiftedTriangle](SequenceProofs/ShiftedTriangle.lean).

At $m=0$ the two reference values are both 1. For every $m>0$, induction on the same zero update shows that the column-zero reference strictly increases with the weight. Thus the printed right side is strictly smaller for every positive shift. See [FirstRange](SequenceProofs/FirstRange.lean).

### Second formula

Let $F(n,k)$ denote the [A380179 double sum](https://oeis.org/A380179), including the leading term $-\binom{n+1}k$. For $0\le k<n$,

$$
F(n,k)=\sum_{0\le i<2^{n+1}} [w(i)\ge k+1]\,T(i,k+1)(-1)^{w(i)-k+1}.
$$

The printed filter $w(i)\le k+1$ retains only weight $k+1$ with nonzero contributions. At $(n,k)=(2,0)$ this gives 3. Adding the contribution $-2$ at $i=6$ gives the correct value 1.

Let $C(N,k)=\sum_{i<2^N}D(i,k)$, and let $P(N,k)$ denote the sum at weight exactly $k+1$. Zero extension identifies the corrected sum with $C(n+1,k)$ and the printed one with $P(n+1,k)$. Splitting words by their last digit gives, for $Y=C,P$,

$$
Y(N+1,k)=(k+1)Y(N,k)+Y(N,k-1)+E_Y(N,k),
$$

where negative columns are zero and

$$
E_C=k\left(\binom Nk-[N=k]\right)+(k+1)[N=k+1],
\qquad E_P=(k+1)^2\binom N{k+1}.
$$

The two sums vanish for $N\le k+1$ and agree at $N=k+2$. For $N>k+1$ the forcing terms satisfy $E_P>E_C$. Induction gives $P>C$ for $N>k+2$. See [WeightBlocks](SequenceProofs/WeightBlocks.lean) and [CutoffComparison](SequenceProofs/CutoffComparison.lean).

To connect this to $F$, group the summands on the diagonal $n=k$ by $k-i+j$. Each group reduces to the highest finite difference of a monic polynomial divided by the factorial of its degree. This gives $F(k,k)=1$. Cancelling a factorial in the double sum then gives

$$
F(n+1,k)=(k+1)F(n,k)+F(n,k-1)+k\binom{n+1}k
\qquad (1\le k\le n).
$$

Together with $F(n,0)=1$, this implies $F(n,k)=C(n+1,k)+[n=k]$ for $0\le k\le n$. On the stated domain $k<n$, the original equality therefore holds exactly when $n=k+1$. See [A380179](SequenceProofs/A380179.lean), [TriangleRecurrence](SequenceProofs/TriangleRecurrence.lean), [SecondRange](SequenceProofs/SecondRange.lean) and the [Chinese derivation](A380971.md).

## Sources and scope

- [Zixuan He, *Binary operator refinements for prescribed excedance sets*](https://doi.org/10.5281/zenodo.25120614) (12 December 2026) proves the marked support, coefficient recurrence and sum for A329369 (10) in Theorem 2.1. Theorem 3.1 and equations (9)–(11) cover (9) and the four formulas of A379817. Theorem 4.1 treats (8) for $n>0$ with the diagonal convention in (12).
- The digit operators in Section 11 follow from [Corteel, Josuat-Vergès, Prellberg and Rubey, Proposition 2](https://arxiv.org/pdf/0811.4606#page=4) at $q=1$ by dividing coordinate $i$ of the evolving row vector by $i!$. The weighted pairing follows by adjointness.
- [Olivier Roland and Codex, *Two corrected identities for Kurkov's binary triangle*](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/kurkov-en.pdf) (29 November 2026) give both counterexamples on page 1 and prove the corrected A380971 identities (1) and (2) on pages 2–3. The [Lean certificates](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/A380971.lean#L78-L91) refute each printed formula. See [PR #63066](https://github.com/lefttosolve2/open-math-agents/pull/63066). The equivalences and strict inequalities in Section 12 address the printed formulas over their full parameter ranges.

See the [prior-work comparison](PRIOR_WORK.md) for source-level distinctions and the [additional results](MIRROR.md) and [two corrections to A380971](A380971.md) for subsequent proofs. In particular, xinjieyua had already given a [proof of the three-parameter MathOverflow identity](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/mathoverflow-434911.pdf) and a [padding correction](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/oeis-a373183-conjecture-5.pdf). NOELOO6's [notes](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/solutions/A373183.md) and [Lean proof](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A373183.lean#L425-L488) include the same small counterexample to A373183 (5). Ma and Zhang provide a [detailed overview of earlier results](https://github.com/mathesis-papers/10.5281-zenodo.24446051-kurkov-s-binary-stirling-row-edge-and-extensions-of-ehrenborg-steingrimsson/blob/868e40121a9a567addeb239f0bbfcb2ccf50bbe4/manuscript/note.tex#L536-L560). A [separate refutation of A380971](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380971.lean) uses the first formula to disprove the conjunction. This project gives separate equivalences and corrected identities for both formulas.

- The source snapshot is the [OEIS Foundation Git export of 2026-12-13](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7). Entries and contributed statements are credited to their authors under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). This project uses zero-based matrix indices in Lean. Some results and counterexamples also occur in prior work.
- Antti Karttunen's [A284005](https://oeis.org/A284005) and Mikhail Kurkov's [A329369](https://oeis.org/A329369), [A341392](https://oeis.org/A341392), [A357990](https://oeis.org/A357990), [A379817](https://oeis.org/A379817) and [A373183](https://oeis.org/A373183) supply the definitions and conjectures. Formula numbers refer to each entry's formula section. The inverse transform appears among the comments of A329369.
- R. Ehrenborg and E. Steingrímsson, [The Excedance Set of a Permutation](https://doi.org/10.1006/aama.1999.0671), *Advances in Applied Mathematics* 24 (2000), 284–299. Their Lemma 6.1 and Theorem 6.3 give the classical restricted-count and inclusion-exclusion background. The binary transform is closely related to these results. The [author's PDF](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) is available online.
- The 2019 [lower-bit recurrence](https://www.trureturing.org/research/oeis-a284005-kurkov-lower-bit-recurrence/) and the April 2023 [two-parameter binomial identity](https://www.trureturing.org/research/oeis-a284005-kurkov-weight-product-binomial/) for A284005 have existing formalizations. They differ from the March 2023 transform treated here.
- The [reversed-coefficient problem](https://mathoverflow.net/questions/473119/) also has an [existing Lean result](https://lefttosolve.com/p/mo-473119). The $k=1$ no-carry formula is related to Julien Lecras's [work on A373183 Formula 2](https://oeis.org/A373183/a373183.pdf). The additional padding factor matters for general $k$.
- A [prior A379817 formalization record](https://lefttosolve.com/p/oeis-a379817) labels its translation as misstated. The present [system](SequenceProofs/Interpolation.lean) and [normalization](SequenceProofs/A379817.lean) are explicit, including uniqueness and a positive pivot.
- The [one-missing-bit question](https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1) is A329369 (5). A [related formalization record](https://lefttosolve.com/p/mo-434911) flags a statement mismatch involving a bounded check of the all-ones example. Here the displayed [original theorem](SequenceProofs/MO434911.lean) includes the missing-bit parameter and all three unbounded indices.
- Related work includes [the rook question](https://mathoverflow.net/questions/408765/) and its [tour inclusion-exclusion formalization](https://lefttosolve.com/p/mo-408765), [an earlier refutation of the unrestricted sixth formula](https://www.trureturing.org/research/oeis-a329369-printed-row-sum-range/), a [Pascal accumulator formalization](https://www.trureturing.org/knowledge/node/adeab20ac6b3d5b6a90545ccaa1a89ac33f93845f1efd5a847cba8063d96794f/), and work on the [extended Stirling recurrence](https://lefttosolve.com/p/mo-435104) and its [falling-factorial identity](https://lefttosolve.com/p/mo-483753). These are prior or related results, and the OEIS labels alone do not establish novelty.
- The reference triangles [A173018](https://oeis.org/A173018), [A062253](https://oeis.org/A062253), [A062254](https://oeis.org/A062254), and [A062255](https://oeis.org/A062255) motivate the diagonal convention. Other index conventions are [A001511](https://oeis.org/A001511), [A007814](https://oeis.org/A007814), [A035327](https://oeis.org/A035327), [A062383](https://oeis.org/A062383) and [A080791](https://oeis.org/A080791).

The search covered OEIS, the cited articles and accessible records of related formalizations. A conjecture label can outlive a proof. No assertion of global novelty or publication priority is made. This is an AI-assisted formalization, and the translation of each problem should be reviewed alongside its source.
