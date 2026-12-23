# Kloosterman fractions with a free numerator and convolutions in arbitrary residue classes

**[Brice Pouly](https://orcid.org/0009-0008-8491-2467)** · [Zenodo v1](https://doi.org/10.5281/zenodo.25572690) · [Hexagon v1](https://hexagonmath.org/2612.06619v1) · **Lean 4.37.1** · **Mathlib 4.37.1**

This development proves all eleven numbered results of the article. Its [single comparison](comparator.json) contains 29 theorems, including the two parts of Theorem 1.2, both estimates in Theorem 12.1, the local term and the sharpness examples. The [proof map](docs/proof-map.md) links each statement to its proof and implementation. The [change log](docs/changes.md) records the mathematical changes, including alternative proofs and extensions.

| Reading the formalization | Reproducing it |
| --- | --- |
| [Independent statements and definitions](NumeratorsChallenge.lean) | [Proved declarations](NumeratorsSolution.lean) |
| [Definitions used inside the proof](FreeNumerator/Statements.lean) | [Proof library](FreeNumerator.lean) |
| [Provenance and scope](formalization.yaml) | [Local checks](scripts/check.sh) |

## What varies with the modulus

Put $X=MN$ and take $I\subset(N,2N]$ and $J\subset(M,2M]$ to be intervals. For each positive modulus $q$ choose a reduced class $c$ and set

$$
\Delta_q(t;c)=\mathbf{1}_{t\equiv c\bmod q}
    -\mathbf{1}_{(t,q)=1}/\varphi(q).
$$

For $M=N=\sqrt X$, the first result is

$$
\sum_{q\le X^{35/69-\varepsilon}}
\sup_{c,I,J,y}\left|\sum_{\substack{n\in I,\ m\in J\\mn\le y}}
\beta_n\Delta_q(mn;c)\right|
\ll_{\varepsilon,\delta} X^{1-\delta}.
$$

The single complex sequence $\beta$ satisfies $\sum_{n\in(N,2N]}|\beta_n|^2\le N$. It may restrict $n$ to any subset of the primes. The variable $m$ has weight one. The class, both intervals and the cutoff may depend on $q$. The estimate holds with or without the cutoff, for $\varepsilon>0$ and every $0<\delta<(69/94)\min(\varepsilon,1/138)$. Here $35/69=1/2+1/138$.

All lengths, dyadic scales and upper cutoffs are real. Intervals in Lean are consecutive sets of integers, including the empty set. A class is represented by a natural number coprime to the modulus. Real frequencies represent the circle modulo one. A maximum over no admissible choices has value zero. The discrepancy at modulus one is zero. The main distribution estimates use $M,N\ge1$ and $X\ge16$.

## Additive twists and a local term

The example at $q=3$, $c=1$, $\xi=1/3$, $\beta_n=\mathbf{1}_{n\equiv1\bmod3}$ gives $i\sqrt3 MN/18$ with absolute error at most $12M+2N$ on the full dyads. It explains the correction in Theorem 1.2.

For $D=X^{1/16}$ look for a reduced $v/d$ of denominator at most $D$ within $\sqrt D/M$ of $\xi$ on the circle. There is at most one if $2D^{5/2}<M$, as in the stated distribution range. If $d$ divides $q$, the term to subtract from the twisted summand for coprime $n$ is

$$
q^{-1}e\big(m(\xi-v/d)\big)
\left(e_d(vc/n)-\frac{\mu(d)}{\varphi(d)}\right),
\qquad e(t)=\exp(2\pi i t).
$$

The division by $n$ in $e_d$ uses the modular inverse. In all other cases the term is zero. Lean first defines the correction as a sum over the qualifying frequencies and proves the empty, singleton and explicit formulas. This also covers zero twist and prime $q>D$, where the correction vanishes. The weight $\beta_n$ multiplies the whole corrected summand.

Let $E_q$ be the supremum of the corrected absolute sum over $c,I,J,\xi$. Write $\mathcal M_Q(E)=(Q\sum_{Q<q\le2Q}E_q^2)^{1/2}$. For this mean each modulus has its own choices. The cumulative quantity is $\sum_{q\le Q_0}E_q+\sup_{1\le Q\le Q_0}\mathcal M_Q(E)$. The last dyadic block in the supremum uses moduli up to $2Q_0$.

* On $X^{37/76}\le M\le Q$ and $Q^{69}\le M^{54}N^{16}$, Theorem 1.2(i) bounds $\mathcal M_Q(E)$ by a constant depending on $\eta>0$ times $X^{1+\eta}(Q^{69}/(M^{54}N^{16}))^{1/80}$.
* Put $\mu_0=\log M/\log X$. On $37/76+\varepsilon\le\mu_0\le16/31$ and $1\le Q_0\le X^{(16+38\mu_0)/69-\varepsilon}$, Theorem 1.2(ii) gives a cumulative bound $O_{\varepsilon,\delta}(X^{1-\delta})$ for $\varepsilon>0$ and every $0<\delta<15\varepsilon/94$. The same bound holds with an extra product cutoff or any monotone upper boundary $m\le h(n)$ in both terms. Either direction of monotonicity on positive integers is allowed.
* For zero twist the upper restriction on $\mu_0$ can be dropped, both on rectangles and under a product cutoff.

## Free numerators and the proof of the estimate

Write $d_q(b)=q/(q,b)$ and $K_q(b;I)=\sum_{n\in I,\,(n,q)=1}\beta_n e_q(b/n)$. For $Q,N\ge1$, $D_0>0$ and each $\eta>0$, Theorem 2.1 gives

$$
\left(\sum_{q\sim Q}\max_{b,I:\ d_q(b)\ge D_0}|K_q(b;I)|^2\right)^{1/2}
\ll_\eta (2QN)^\eta\sqrt{QN}\,\|\beta\|_2
\left(Q^{-1/80}(Q/N)^{1/5}+N^{-1/34}+D_0^{-1/2}\right).
$$

For $N=Q$ and $2\le D_0\le Q$ there exists one sequence with $|\beta_n|\le1$ and norm at most $\sqrt Q$ giving a lower bound $Q\sqrt{Q/D_0}/256$. This shows the need for the last term up to the loss in the upper bound when $D_0\le Q^{1/40}$. Another term may dominate outside this range.

Proposition 2.2 treats a block $b=c_s(\kappa_s+h)$ for integers $0\le h\le H$ at each modulus $Q<s\le2Q$, with arbitrary starting point, unit multiplier, inner coefficients bounded by one and intervals depending on $(s,h)$. A nonzero inner coefficient requires $(s,\kappa_s+h)\le H$. The outer weights and the common sequence have squared norms at most $Q$ and $N$. Write $\mathcal B$ for the sum over $s,h$ of the two weights times $K_s(b;I_{s,h})$. Then

$$
\frac{|\mathcal B|}{QNH}\ll_\eta (2QN)^\eta
\left(\sqrt{\frac{1+N/Q}{U}}
+\left(\frac{Q}{NUH^3}\right)^{1/8}
+\sqrt{\frac{QU}{N}}Q^{-1/16}H^{-1/8}\right)
$$

for every $\eta>0$. The proof works for $Q,N\ge1$, $1\le H\le\min(U,128QU/N,\sqrt Q)$ and $U\le(2QN)^4$. In the first edition the multiplier in $128QU/N$ was $4$. The proof removes the lower logarithmic cutoff on $U$ by using trivial estimation at small scales and primes in $(U,64U]$ at larger scales.

The amplification follows Duke, Friedlander and Iwaniec. After squaring, the starting points at the two moduli may be unrelated. Lemma 5.1 removes a largest root class for each divisor test and bounds the remaining sum of square roots of gcds for any such selection. A determinant defines coincidence, also for zero slopes. Lemma 5.2 counts signed quadruples with a given rational root, as well as quadruples on which both forms vanish. The proof uses sparse vectors indexed by primes. Lemma 6.1 bounds the integral of the fourth power over the unit interval after summation over the two moduli and the shared index. The index set can be any finite set. Rows permit bounded factors depending on the triple and the residue of the selected integer modulo the shared modulus. The explicit support and height conditions appear in `Window`, `Row.Valid` and `Batch`. Sampling only needs rational points. Completion uses the full classical Weil–Estermann estimate $\tau(q)\sqrt q\sqrt{(q,a,b)}$, including prime powers, modulus one and vanishing coefficients.

## Conductors and Fourier weights

Proposition 11.1 applies to two complex sequences on a rectangle or below a monotone boundary. The first sequence may depend on $q$ and has norm at most $\sqrt M$ for each modulus. The second is common and has norm at most $\sqrt N$. Use the distribution range above with $\varepsilon=0$. Let $C_q(F)$ subtract all characters of conductor at most $F$ from the congruence and let $H_q(D_1)$ retain additive frequencies of denominator strictly above $D_1$, without Ramanujan subtraction. For $1\le F\le X^{15/608}$ and $X^{1/16}\le D_1\le X$ the proof gives

$$
\mathcal M_Q(C(F)-H(D_1))/X
\le (2^{21}\log(2X))^8
\left(F^{-1/2}+\sqrt{(1+Q/M)D_1/N}\right).
$$

At equal lengths with $Q\le X^{35/69}$ and $D_1=X^{1/2-1/138-\sigma/2}$, $0<\sigma<1/10$, the square root is at most $\sqrt2 X^{-\sigma/4}$. The retained frequencies satisfy $(q,k)<X^{1/69+\sigma}$ as soon as $X^{\sigma/2}\ge2$. For prime $q>D_1$ all nonzero frequencies remain.

Theorem 12.1 supposes in addition that each first sequence is represented on its dyad by a finite complex measure on the circle of total variation at most $A$. The integral of the absolute value of its Fourier polynomial always gives an admissible cost. The cumulative bound for $C(F)$ is

$$
\ll_\eta X\left(A X^{-\delta+\eta}+\log(2X)^{10}F^{-1/2}\right)
$$

for $\eta>0$ and the enlarged range of $F$ above. For a rectangle put $\theta=\log Q_0/\log X$. The exponent $\delta$ is the following minimum, called `margin` in Lean.

$$
\omega=\min\left(\frac{16+38\mu_0-69\theta}{80},
\frac{16(1-\mu_0)-15\theta}{80},
\frac{76\mu_0-37}{78},
\frac{1-\mu_0}{34}\right).
$$

A monotone boundary gives $\delta=40\omega/47$. The primary source uses $F\le X^{1/64}$ in both Sections 11 and 12. The proof also gives arbitrarily large balanced examples ruling out any additional fixed negative power of $F$, even with a fixed logarithmic loss and $\eta=1/320$.

With $A\le X^{\delta-\eta}$, the full discrepancy $C(1)$ saves every power of the logarithm under interval Siegel–Walfisz estimates on either factor, uniform in the family. For any requested order the formal proof specifies a finite order of cancellation that suffices. For a sequence on the dyad of length $Y$ the condition at all orders means an $O_{B,C}(Y/\log(2X)^B)$ bound for all interval twists by nonprincipal characters through $\log(2X)^C$, for every $B,C>0$. Imprimitive characters are included.

Corollary 12.2 fixes $\varepsilon,\rho>0$ and adds $Q_0\ge X^\rho$ to the distribution range. Uniform interval cancellation on the second sequence is equivalent to all logarithmic savings for the uncorrected pure phase sums. It is also equivalent to testing just class one and phases $k/q$ on the initial $\lfloor M/q\rfloor$ complete periods of the first interval, with a separate bound at each $q\le Q_0$. These tests retain arbitrary second intervals.

## What the prime application covers

The proof of Heath-Brown’s identity uses Mathlib’s von Mangoldt function, real cutoff $(2x)^{1/k}$ and every integer $k\ge1$. The sum of all dyadic boxes agrees with that function up to $2x$. Corollary 13.1 fixes $k\ge2$ and $37/76<\alpha<1$. Choose any collection of boxes in which at least one constant or logarithmic factor has dyadic lower endpoint at least $x^\alpha$. Each box is counted once. For $0<\theta<(16+38\alpha)/69$, summing the maximal discrepancy of the selected sequence on $(x,y]$, $x\le y\le2x$, through $x^\theta$ gives a power saving. The quantitative form includes the range $\theta<\alpha$ by direct counting. The complementary boxes are uncontrolled. The theorem leaves the level of distribution of the primes themselves open.

## Reproduction and attribution

```sh
lake exe mathlib/cache get
lake build
bash scripts/check.sh
```

`lake build` builds the proved solution. The script also compiles the independent Challenge, checks the statement texts, compares the compiled declarations and prints the axioms of every proof. It also traverses the dependencies of their types and proof terms, checking for unapproved axioms, placeholders and native evaluation. The 29 deliberate `sorry` placeholders belong only to the independent Challenge. The Solution has no import of that module. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no assumption concerning zeros of L-functions.

* The [first-edition supplement](FreeNumerator/Seed.lean) provided twelve finite checks in Lean 4.35.0. It is credited under CC BY 4.0. The mathematical article remains under its own licence.
* The [Weil Bounds Toolkit](https://github.com/charliedorsey/weil-bounds-toolkit/tree/7adcd23667b063ae54cc0e8707c89ce259e8fd31) by Charlie Dorsey of Raccoon Labs supplies the prime estimate, CRT and completion tools. The proof of the prime-modulus bound follows Harcos’s exposition. The toolkit reports substantial AI contributions. This project ports the necessary sources and proves the general prime-power estimate and common-factor descent.
* The elementary divisor bounds come through [P1](https://github.com/Vulkin-prog/paper-p1-lean/tree/67f875699ea5bb249823294259d81bddda0f16c8) from Paper C. The pinned [prime variance library](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies finite sampling, characters, Gauss sums and norm estimates. The historical comparisons in Section 3 are outside the formalization.
* Brice Pouly is the author of the article and responsible maintainer of this formalization. He selected the paper, scope and toolchain. OpenAI Codex (GPT-6) designed and implemented the new proofs, ported sources, checked alignment and prepared this repository. The article also reports substantial AI assistance. The review was performed by the same agent. No independent human verification or claim of priority for the new variants is implied.

Original Lean code is under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) for source versions, adaptations, licence exceptions and mathematical references.
