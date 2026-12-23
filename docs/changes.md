# Changes relative to the first edition

[Reference text](https://doi.org/10.5281/zenodo.25572690). The source PDF has SHA-256 `2a5e8d8c41a49cdabae03244be7546eed8904a85f1ab3c3a805e64e7214f8965`.

## Divisor sums in §5

The proof of (5.1) uses the first moment of the gcd itself. For any set of positive moduli bounded by $X$ and any nonzero integer $j$, the sum of $(a,j)$ is at most $X\tau(|j|)$. Restricting the moduli costs nothing. Taking square roots inside the sum gives the bound used in the paper.

## External estimates

The twelve finite checks supplied with the paper have been ported from Lean 4.35.0. The proof of the prime Weil bound comes from the Weil Bounds Toolkit, originally on Lean 4.34.0. Its squarefree estimate assumes a unit coefficient. In (6.2) one needs to account for repeated prime factors and nonunit coefficients. The distinction matters in using this library.

The P1 files supply an elementary proof of the subpolynomial divisor bound. All ported files retain their original attribution. See [NOTICE](../NOTICE).

## Lemma 5.1

The selection quantifier covers *every* way to break ties among largest classes. The finite estimate permits arbitrary subsets of positive moduli, repeated indices and zero leading coefficients if a class is defined by a vanishing determinant. For nonzero leading coefficients these are the rational root classes of the paper. The final statement permits any fixed polynomial degree and bounds the size of the selected list separately.

## Shared primes in §7

For an integer $i>0$ the count of positive $j\le X$ with every prime factor dividing $i$ is at most $X^{1/k}\tau(i^k)$, for every positive integer $k$. Indeed write $j=b^k d$ by removing prime kth powers while possible. Then $d\mid i^k$. This finite bound replaces the Euler product in the proof of (7.2), even allowing proper subsets of the prime support.

## Lemma 5.2

There is a shorter alternative to enumerating the partitions of four indices. To a triple $(v,r,h)$ attach a vector supported at $v$ with value $r(P+Dh)\bmod v$, setting this value to zero for $v\mid D$. Clearing the distinct prime denominators gives an equality of two pair sums. For each fixed prime there are $O(HL^3)$ triples supported on its axis, counting all zero vectors, and $O(L^3)$ triples at each nonzero value. Here $L$ bounds the divisor functions of the relevant integers.

The sum of two vectors has zero, one or two nonzero coordinates. At zero its multiplicity is bounded by the square of the number of zero vectors plus the number of triples times the nonzero multiplicity bound. For one coordinate both summands are supported on its axis. For two, the coordinates determine both nonzero values up to order. The resulting [energy estimate](../FreeNumerator/Energy.lean) gives $O(L^{12} U^2 H^2)$ lists. No reduction of $P/D$ to lowest terms is necessary. The root must be selected before fixing the second modulus. Its contribution is counted afterwards.

## Completing a progression in §6

The [complete sum bound](../FreeNumerator/Estermann.lean) proved here is

$$
 |S(a,b;q)|\le \tau(q)\sqrt q\sqrt{(q,a,b)}.
$$

This is the classical estimate in the paper. The first implementation used the coarser divisor loss $\tau(q)^3$. Cancelling 2 for odd primes in both counts gives the single divisor factor. The argument keeps $q=1$ and both zero coefficients. It imports the prime bound and CRT factorization from the Weil Bounds Toolkit and supplies the general prime-power step and common-factor reduction.

For $q=p^k$ with $k\ge 2$, write $q=m^2 r$ with $m=p^{\lfloor k/2\rfloor}$ and $r\in\{1,p\}$. If the inverse coefficient is a unit, average the summand at $x(1+mz)$ over $z$ modulo $q$. Since $q\mid m^3$, the inverse multiplier is exactly $1-mz+(mz)^2$. Translation by $r$ in the quadratic sum leaves only $bx^2=a\bmod m$. Relative to one solution $y$, each solution satisfies $2x=\pm2y\bmod m$. Put $c=1$ for odd primes and $c=2$ for the prime two. This gives at most $2c$ classes of roots. A second translation and additive orthogonality bound the squared normalized quadratic sum by $c/r$. Thus the complete sum has modulus at most $2c\sqrt{cq}$. This is at most $(k+1)\sqrt q$ for every odd prime, and also for $p=2$ with $k\ge 5$. For $q=4,8,16$ use the elementary bound $q$. Interchange coefficients by inversion if necessary. A common prime in both coefficients descends by uniform averaging over lifts of units. CRT handles the remaining coprime product.

The [incomplete estimate](../FreeNumerator/Reciprocal.lean) pays $1+\log q+K/q$ on a progression of $K$ consecutive terms with invertible step. The $K/q$ term accounts for the mean. This gives the estimate needed in (6.2) with the divisor loss above.

## The classes in (6.3)

The [row estimate](../FreeNumerator/CompletedRow.lean) allows the shared phases and coefficients to be replaced by any function of the triple and the residue of $n$ modulo $w$, bounded in absolute value by one. The proof first counts the classes modulo $Cw$ and sums their lengths before bounding the result. It remains valid when $C$ and $w$ have common factors. The extra divisibility conditions in Möbius inversion use a least common multiple as step.

## The fourth moment

[Lemma 6.1](../FreeNumerator/Parseval.lean) is stated with a Lebesgue integral over $[0,1]$ and a finite set of shared frequencies. The intermediate [Parseval form](../FreeNumerator/Fourth.lean) can be used without integration. Both results permit a different admissible subset of the first dyad and real endpoints. They hold for primes $H<v\le 64U$, leaving room to use elementary bounds for the prime counting function in the amplification.

To recover the paper's polynomial, set $x=s_0$, $y=t_0$, $g=(x,y)$, $e_1=x/g$, $e_2=y/g$ and $w=[x,y]$. In [the rows](../FreeNumerator/Inputs.lean), take $p=e_1au$, $d=e_2$, $k=\kappa_s$ and $c=-c_s/(xe_2)\bmod a$. Then the test $p-dvb=rn$ recovers the signed difference. The factor $G$ is the product of $\gamma_{s,h}$ and the two phases of moduli $x,y$ in (4.6). It depends on $n$ only through its residue modulo $w$. The shared index set is $\mathbb Z/y\mathbb Z$ and the window radius is $R_g$. The [change of variables](../FreeNumerator/Recode.lean) checks both directions on the support. The height $X$ in the Lean statement can be any sufficiently large fixed power of $2QN$, so a loss $X^\epsilon$ gives all the subpower losses used here.

Only active triples enter the [root counts](../FreeNumerator/Active.lean). On this support the nonzero divisor target is automatically $r n$ with $n>0$. No extra nonvanishing hypothesis is needed. The [allocation](../FreeNumerator/Allocation.lean) makes the choice of roots before any tests on $b$. For the exceptional case the count saves a whole factor of $H$, so the coarse replacement of $\sqrt H$ by $H$ also suffices.

## Spacing and sampling

The proof of [(4.7)](../FreeNumerator/Sites.lean) uses signed differences $j$ and the small representatives $m$ with $am=c_b j\bmod b$. For any two solutions $a,a'$ the unit $c_b$ gives $b\mid j(a-a')$. Counting a single class modulo $b/(b,j)$ and then summing $(b,j)$ over $b$ with $j$ fixed yields the stated estimate. The count includes $b=1$.

For [(4.8)](../FreeNumerator/Sampling.lean) a greedy selection retains a separated set of samples in decreasing order of weight. Its weighted sum multiplied by the largest neighbourhood size dominates the original sum. Applying the finite rational large sieve to the square of the polynomial yields a factor $116 R_g$ on the retained set. The argument keeps repeated points and requires only rational samples, as in the application. This removes differentiation from the proof.

The [combination](../FreeNumerator/Joint.lean) with Lemma 6.1 and the [parameter estimate](../FreeNumerator/Shared.lean) work with fourth powers. Both contributions at shared prime powers follow from $E t_0\sqrt{s_0}\le 7g s_0^2$ for $s_0\ge t_0$.

## Common prime powers

The [split](../FreeNumerator/Common.lean) in (4.3) can be computed as $s_0=(s,t^s)$ and $t_0=(t,s^t)$. The proof uses the maximality of these divisors and the elementary inclusion of sets of prime divisors. No factorization algorithm is needed.

[Reindexing](../FreeNumerator/Recode.lean) gives an explicit bijection between active triples $(v,n,h)$ before the change of variables and $(v,r,h)$ afterwards. Both directions use the actual coprimality tests. The proof of the [two phases](../FreeNumerator/Transfer.lean) divides by units only and never inverts $r$ at a common prime.

The [regular off-diagonal estimate](../FreeNumerator/OffSum.lean) includes the sum (7.2) with the original quadratic constraint on the outer weight. Its proof uses the [power stripping bound](../FreeNumerator/Smooth.lean) in place of the Euler product.

## Proposition 2.2 without the lower logarithmic cutoff

The [finite estimate](../FreeNumerator/Blocks.lean) requires $Q,N\ge 1$ and $1\le H\le\min(U,128QU/N,\sqrt Q)$. With $U\le(2QN)^4$ the loss is $O_\eta((2QN)^\eta)$ and the three terms on the right are unchanged. In particular the lower restriction $(\log(2QN))^4\le U$ can be omitted from Proposition 2.2.

Here is why the extension costs no power. Choose one subpolynomial allowance $L$ for divisor counts, logarithms and the common-prime estimates. If $U\le L^2$, the trivial bound is absorbed by $L\sqrt{(1+N/Q)/U}$. Otherwise the [elementary prime count](../FreeNumerator/PrimeSet.lean) gives at least $4U/\log U$ primes in $(U,64U]$. Removing the primes dividing $n$ costs at most $L$. This leaves at least $U/L$ choices. The wider interval replaces $4QU/N$ by $128QU/N$ in the bound on differences. All factors of 128 are absolute.

[Interval removal](../FreeNumerator/Remove.lean) uses a finite Fourier expansion modulo $\lfloor 2N\rfloor+1$. The sum of the common majorant is at most $3+2\log(\lfloor 2N\rfloor+1)$. This works for empty intervals and a different subinterval for every pair $(s,h)$.

## Unit numerators in §8

The choice of amplifier after (8.2) can omit the logarithmic multiplier by the preceding extension of Proposition 2.2. The [calculation](../FreeNumerator/UnitRate.lean) uses $U=\max(W^{1/10}(W/Y)^{-3/5},W^{1/16}Y/W)$. On the nontrivial range it satisfies $1\le U\le\max(W,Y)$.

For the other estimate the [reduction of frequencies](../FreeNumerator/Fractions.lean) keeps $0/1$. The [single-modulus inequality](../FreeNumerator/UnitFourier.lean) recovers exactly the factor $\tau(d)^3$ of the paper. Two factors come from squaring Weil–Estermann and one comes from Cauchy's inequality over the divisors. The [additive large sieve](../FreeNumerator/Farey.lean) has constant $56Y+16W^2$ in the squared estimate. After [combining both estimates](../FreeNumerator/UnitBoth.lean) the powers in (8.4) are unchanged.

## Theorem 2.1, a shorter lift

The [maximum](../FreeNumerator/Maximum.lean) runs over all representatives and all subintervals, with value zero if the denominator cutoff is impossible. The [reduction](../FreeNumerator/Lower.lean) covers the trivial ring of modulus one and the zero numerator.

Apply Cauchy over the Möbius divisors $g\mid(q,b)$ **before** summing over the moduli. It costs at most $\tau(q)$. Bound the square of the maximum by the [positive sum](../FreeNumerator/Descent.lean) over all possible $g,d$ with $gd\mid q$. For $d\sim W$, the number of such moduli is at most $2Q/(gW)$. The factor $g^{-2}$ from this count and the length $N/g$ absorbs the square of the crude bound $2g$ for the change in the three terms of (8.4). The [remaining energy](../FreeNumerator/LiftRate.lean) sums to at most $\sum_n\tau(n)|\beta_n|^2$. This avoids Minkowski and the separate convergence calculation after (8.5), while preserving all three powers of (2.1). The [statement](../FreeNumerator/Free.lean) permits $Q,N\ge1$ and any $D_0>0$.

## Separating the local term

The [pointwise Fourier identity](../FreeNumerator/Center.lean) uses the uniform projection on units and the Ramanujan sum. [Uniqueness on the circle](../FreeNumerator/Nearby.lean) and [the explicit local term](../FreeNumerator/Correction.lean) hold as soon as $2D^2\sqrt D<M$. The zero frequency is included. Each [error term](../FreeNumerator/Expansion.lean) is defined before summing over $n$, so the interval of $m$ may depend on $n$.

One can dispense with the harmonic sum over all fractions of denominator at most $D$ in §9. Work separately at each $d\mid q$. At most one residue lies at distance less than $1/(2d)$ from the twist. Away from the local window this one costs at most $M/(q\sqrt D)$. Each of the remaining at most $d$ residues costs at most $d/q$. [Summing over divisors](../FreeNumerator/Small.lean) gives $\tau(q)(M/\sqrt D+D^2)/q$ for the sum of absolute weights. This gives the same powers with subpolynomial losses.

## Signed blocks in §9

Use the [integer offset](../FreeNumerator/Offsets.lean) $h=k+q\operatorname{round}(\xi-k/q)-\operatorname{round}(q\xi)$. This makes the distance identity exact even in a tie. The bound $|h|\le q\lVert\xi-k/q\rVert_{\mathbb T}+1/2$ gives the weight $1/H$ on each signed block. A common shift and a position in $[0,H)$ [encode all retained terms](../FreeNumerator/ToBlock.lean). [The exceptional positions](../FreeNumerator/Sparse.lean) inject into the divisors of $q$.

[Parseval with fibers](../FreeNumerator/Spectrum.lean) gives $q+2N$ in place of $q+N$ by counting in $(0,2N]$. The [joint bound](../FreeNumerator/Rectangle.lean) is homogeneous in the common sequence. For each width the proof permits a separate choice between the trivial bound, Parseval and the block estimate. All four local choices, including the real twist, can vary independently across moduli.

## The triangle and short rectangles

The [triangle inequalities](../FreeNumerator/Triangle.lean) are proved by taking logarithms of positive monomials. They need no division by $\log Q$. This also checks the endpoint of the tail estimate where the logarithmic exponent is zero. [Theorem 1.2(i)](../FreeNumerator/Supremum.lean) takes the supremum inside the second moment. The proof uses independent choices and finite induction and needs no assumption that the supremum is attained.

For the other ranges, write $R=X^\omega$. The [four inequalities](../FreeNumerator/Room.lean) for $R$ suffice for the [short rectangle estimate](../FreeNumerator/Shorter.lean), even without specifying how $R$ was chosen. The bound allows up to $2M/K$ integers rather than assuming that a real interval of length $M/K$ has at most $M/K$ integers. The condition $K\le R$ ensures $M/K\ge1$.

## Disjoint intervals and a moving boundary

The [tree](../FreeNumerator/Mesh.lean) starts at $(Y,2Y]$ itself. At depth $i$ there are $2^i$ equal real subintervals, with integer points assigned by the same half-open convention. Once $2^i\ge Y$, every nonempty node contains one integer. [Each interval](../FreeNumerator/Nodes.lean) uses at most two maximal nodes per level. The [abstract disjoint estimate](../FreeNumerator/Separate.lean) costs at most $2(i+1)^2$ in the square for a tree ending at depth $i$. It applies to arbitrary rows and to any finite family of disjoint input intervals per row.

The [prefix decomposition](../FreeNumerator/Bisection.lean) accounts separately for each complete left child and the remaining partial cells. At the final level, [a pointwise majorant](../FreeNumerator/Partial.lean) bounds the absolute corrected kernel by $\Re\Delta_q+4L/Q$ where $L$ bounds the divisor counts. This lets the same disjoint estimate handle the full cells at zero twist with input $|\beta|$. The [result](../FreeNumerator/Moving.lean) retains the exponent $40\omega/47$ for every monotone boundary, including either sign of monotonicity.

## Explicit power savings in Theorems 1.1 and 1.2

In the [cumulative range](../FreeNumerator/Margin.lean), each term defining $\omega$ is at least $3\varepsilon/16$. For the second term this uses $\mu_0\le16/31$. Thus every $0<\delta<15\varepsilon/94$ works in [Theorem 1.2(ii)](../FreeNumerator/Totals.lean), simultaneously for rectangles, product cutoffs and arbitrary monotone boundaries. In particular $\delta=\varepsilon/8$ works. No value at the upper endpoint is asserted.

In [Theorem 1.1](../FreeNumerator/Balanced.lean) put $e=\min(\varepsilon,1/138)$. At $\mu_0=1/2$ and $\theta=35/69-e$ the minimum in (10.1) is $69e/80$. After the boundary loss any $0<\delta<69e/94$ works for both maxima. Larger $\varepsilon$ require only a subset of the moduli at $e=1/138$. These explicit values follow from the powers already in the paper.

The [summation](../FreeNumerator/Cumulative.lean) treats $q=1$ separately and uses real dyadic scales including both endpoints of the allowed range. The complex coefficients require only the stated quadratic norm bound.

### Section 11, induced characters

* The logarithmic estimate for q/φ(q) is proved here from supermultiplicativity of φ and the elementary weighted divisor sum. The square of a harmonic sum suffices for the unspecified log power in the statement.
* The weighted multiplicative large sieve retains the exact factor f/φ(f), including conductor one. We apply the binary interval decomposition after adding the conductor bands. This bounds a full conductor window in one application and keeps the cost logarithmic. The argument allows the partition to depend on q.

### Section 11, comparison of the two projections

* [The exact imprimitive formula](../FreeNumerator/InflatedGauss.lean) keeps the Möbius factor and the value of the inducing character. At frequency zero the reduced denominator is one. Characters are extended by zero on nonunits throughout, also at imprimitive levels.
* [Leakage](../FreeNumerator/Leak.lean) costs at most a divisor count times a squared harmonic sum after separating the frequencies according to their exact denominator. The sum over q of the divisor count is logarithmic on average. No subpower allowance is required here.
* [The comparison](../FreeNumerator/TransferDomain.lean) holds for a more flexible range. Put $W=\max(1,Q/M)$. Suppose $1\le M,N,Q,D\le X$, $F\ge 1$ and there is a $K\ge WF$ with $K^4\le M$, $K^2\le N$ and $FK\le D$. For arbitrary disjoint pieces at each depth, apply the induced sieve on $F<f\le D$ below $d=K^2$, and on $K<f\le D$ above that point. The leakage inequalities $WF/D\le 1/F$ and $WK/K^2\le1/F$ absorb the other two pieces. A half-integer displacement leaves each prefix unchanged and makes the last partial cells empty.
* The resulting upper bound for the quadratic mean divided by $MN$ is $(2^{21}\log(2X))^8\sqrt{1/F+WD/N}$. The numerical constant is deliberately generous. In the published range $X=MN$ we have $W\le X^{1/76}$. Taking $K=X^{23/608}$ allows $F\le X^{15/608}$ in place of $X^{1/64}$ at $D\ge X^{1/16}$. The separate remainder $X^{-1/100}$ is unnecessary. Within the original range this last omission alone is no gain in order, as $F^{-1/2}\ge X^{-1/128}$ already covers that remainder.

### Section 12, Fourier weights

[FourierNorm](../FreeNumerator/FourierNorm.lean) uses a complex vector measure on the actual circle, the bilinear pairing given by complex multiplication and the variation measure. The Dirac measure realizes cost one for a single phase. Only the estimate of the additive tail pays the Fourier norm. [The cutoff estimate](../FreeNumerator/WeightCut.lean) inherits the enlarged range of Proposition 11.1 and works with log exponent 10. The exponent in the power term is unchanged.

* [Möbius inversion in the level](../FreeNumerator/TwistSmall.lean) gives $\mu(g)\mathbf{1}_{g\mid n}=\sum_{e\mid g}\mu(g/e)\mathbf{1}_{(n,e)=1}$. This works for every g. It removes the need to separate squarefree values or to estimate the tail of a divisor series. A second-moment bound for the divisor count suffices.
* To recover a saving of $\mathcal L^{-B}$, put $P=5B+45$. It suffices to test nonprincipal characters up to $\mathcal L^{2(B+10)+2P}$ with relative error at most $T\mathcal L^{-3P}$ on all subintervals. The side satisfying this finite test can depend on the modulus, with the same T. The cutoff is clipped at $X^{1/64}$ so the proof covers all $X\ge16$ uniformly.

* [Pure phases](../FreeNumerator/PureTesting.lean) on real dyadic scales may have norm slightly above $\sqrt M$, since $(M,2M]$ may contain more than M integers. Applying Theorem 12.1 to half the phase and multiplying back costs a harmless factor two.
* [The converse](../FreeNumerator/Converse.lean) only needs tests with class one, rational phases $b/q$ and the leftmost complete periods inside $(M,2M]$. One can drop the sum over moduli and the quadratic mean from these tests. Finite Parseval bounds the sum of absolute Fourier coefficients by $\sqrt q$. For $M\ge 2q$ the resulting loss is at most $2q^{3/2}$ in place of a constant times $q^2$. The proof retains imprimitive characters and uses a separate elementary bound before the long periods are available.
* The [sharpness example](../FreeNumerator/Sharpness.lean) is a quantified counterexample to every further fixed power of the conductor, even allowing an arbitrary fixed logarithmic loss. For a prime $p\ge5$, take $M=N=Q_0=p^{320}$ and $F=p/2$. Every pair of full periods contributes $p-1$, giving $\mathcal M_{p/2}\ge MN/(16\sqrt F)$. The proof uses the actual character weights, their complex measures, and a fixed power allowance $\eta=1/320$.
* The [Fourier inversion bound](../FreeNumerator/FourierGrid.lean) admits a finite representing measure. Average the cost of a shifted equally spaced grid over its shift and use a shift at which the cost is no larger than this average. Every grid with more than $2M$ points recovers the coefficients exactly.

## Free factors in the prime identity

* [The identity](../FreeNumerator/PrimeIdentity.lean) is proved for all positive integers $k$, throughout $1\le n\le2x$, with the von Mangoldt function of Mathlib. The exact support argument uses strict vanishing at and below the real cutoff $(2x)^{1/k}$, also when the cutoff is integral.
* In [the decomposition](../FreeNumerator/PrimeBoxes.lean), row $j$ in Lean refers to row $j+1$ of the displayed formula. All factor positions are distinguished. A box contributes once, even if it admits several choices of a long free variable. The initial dyad $(1/2,1]$ is retained.
* The [untwisted extension after Theorem 1.2](../FreeNumerator/Untwisted.lean) keeps the quadratic term as well as both maxima. The error on any interval is at most one by completing periods and estimating the remaining subset and its complement together. This part allows an arbitrary upper cutoff for each value of the other variable.
* [The coefficient norm](../FreeNumerator/BoxBounds.lean) follows by induction on a product of arithmetic functions. One divisor bound and one logarithmic allowance per factor suffice, with no bound on a number of ordered factorizations taken as input.
* The [quantitative version](../FreeNumerator/Primes.lean) allows every positive $\delta$ below

$$
\max\left(\alpha-\theta,
\min\left(\frac{16+38\alpha-69\theta}{94},\ \frac{40(76\alpha-37)}{47\cdot78},\ \frac{16-31\theta}{110},\ \frac{20(1-\theta)}{819}\right)\right).
$$

The proof switches at $\mu=\theta+\gamma$, with $\gamma$ just above the desired saving. For longer factors, direct counting suffices. For shorter ones, substitute this upper bound for $\mu$ in the second and fourth terms of the moving-boundary estimate, and the lower bound $\alpha$ in the other two. The strict slack absorbs the dyadic scale changes and elementary losses. In particular for $16/31<\alpha\le1$ one may go up to every $\theta<\alpha$, by the elementary argument alone. This is a result on selected terms, with no assertion about the remaining boxes or the distribution of primes as a whole.

## A lossless lower bound after Theorem 2.1

The [lower bound](../FreeNumerator/DenominatorSharp.lean) works for every $2\le D_0\le Q$, with $N=Q$. One common sequence satisfies $|\beta_n|\le1$, $\|\beta\|_2\le\sqrt Q$, and

$$
\left(\sum_{q\sim Q}\max_{b,I:\ d_q(b)\ge D_0}|K_q(b;I)|^2\right)^{1/2}
\ge \frac Q{256}\sqrt{Q/D_0}.
$$

Take the least power of two $d$ strictly above $D_0$. Thus $4\le d\le2D_0$. On odd integers take $\beta_n=e_d(-1/n)$ and on even integers take zero. For $q=kd$ and $b=k$ all phases cancel. The coprimality condition has period $2k\le Q$. Taking full periods gives a lower bound $Q\varphi(k)/(4k)$. Put $R=Q/d\ge1/2$. By the totient divisor identity and supermultiplicativity,

$$
\sum_{k\le 2R}\frac{k}{\varphi(k)}
\le 2R\sum_{a\le 2R}\frac{\tau(a)}{a^2}\le 8R.
$$

Two applications of Cauchy's inequality give the displayed result. It removes the subpower loss in the lower bound. On $2\le D_0\le Q^{1/40}$ it gives the stated sharpness up to the loss in the upper bound. Outside this last range another term in the upper bound may dominate.

## The example at modulus three

For arbitrary nonnegative real scales, the [opening example](../FreeNumerator/ModThree.lean) differs from $i\sqrt{3}MN/18$ by at most $12M+2N$. Summation by complete periods controls both endpoint errors, including dyads containing fewer than three integers.

## The balanced example in §11

For the proposed $D_1=X^{1/2-1/138-\sigma/2}$ and $1\le Q\le X^{35/69}$, the [second term](../FreeNumerator/TailExample.lean) inside the logarithmic factor in Proposition 11.1 is at most $\sqrt2 X^{-\sigma/4}$. The strict inequality $(q,k)<X^{1/69+\sigma}$ on the additive tail holds as soon as $X^{\sigma/2}\ge 2$. At [prime moduli](../FreeNumerator/LocalPrime.lean) above any denominator cutoff, this tail contains all nonzero frequencies. The local correction in §1 vanishes there for every phase and every window width.
