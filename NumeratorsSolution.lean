module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import FreeNumerator

/-! # Proofs for Kloosterman fractions with a free numerator

All terms in these statements use the implementations proved in FreeNumerator.
The independently elaborated definitions are in NumeratorsChallenge.
-/

open Finset Real
open scoped Classical ComplexConjugate

noncomputable section
@[expose] public section

namespace FreeNumerator.Paper
open PrimeVariance List4 Conduct
variable {M N Q D ε δ η ξ X σ : ℝ} {q k d v n : ℕ} {ι : Type*}

/-! ## Distribution in arbitrary reduced classes -/

/-- Theorem 1.1. Both estimates hold for the same range of savings. The class and product bound may change with q. -/
theorem balanced (he : 0 < ε) (hd : δ < 69/94 * min ε (1/138)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℝ}, 16 ≤ X → ∀ β : ℕ → ℂ, l2 (box √X) β ≤ √(√X) →
      (∑ q ∈ upto (X^(35/69-ε)), balancedMax (√X) (√X) β q) ≤ C*X^(1-δ) ∧
      (∑ q ∈ upto (X^(35/69-ε)), balancedProductMax (√X) (√X) β q) ≤ C*X^(1-δ) := by
  exact thm_1_1 he hd

/-- Example before (1.2). The uncorrected twisted sum has a nonzero main term. -/
theorem modulus_three (hm : 0 ≤ M) (hn : 0 ≤ N) :
    ‖rectangle (fun n => if (n:ZMod 3) = 1 then 1 else 0) (box N) (box M)
      (fun m n => phase ((m:ℝ)*(1/3))*delta 3 1 (m*n)) -
      Complex.I * (√(3:ℝ):ℂ) * (M*N) / 18‖ ≤ 12*M + 2*N := by
  exact Examples.at_three hm hn

/-- There is at most one reduced fraction in the local window. -/
theorem unique_fraction {d' v' : ℕ} (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) (h' : closeTo M D ξ d' v') : d = d' ∧ v = v' := by
  exact close_unique hm hD hw h h'

/-- The local index set is empty when there is no eligible fraction with denominator dividing q. -/
theorem no_fraction (hq : 0 < q) (h : ¬∃ d v, closeTo M D ξ d v ∧ d ∣ q) :
    localIndices M D ξ q = ∅ := by
  exact local_empty hq h

/-- If a fraction exists, its denominator decides whether the term occurs. -/
theorem local_index (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) :
    localIndices M D ξ q = if d ∣ q then {liftNum q d v} else ∅ := by
  exact local_single hq hm hD hw h

/-- Equation (1.3) at a single pair. Summing with weights β gives the local term for any of the domains. -/
theorem local_term (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) (hd : d ∣ q) (c m n : ℕ) :
    phase (m*ξ)*localCoeff M D ξ q c m n =
      if n.Coprime q then (q:ℂ)⁻¹ * phase (m*(ξ-(v:ℝ)/d)) *
        (ch d ((v:ZMod d)*c*(n:ZMod d)⁻¹) - average d) else 0 := by
  exact local_explicit hq hm hD hw h hd c m n

/-- At frequency zero the local term vanishes. -/
theorem zero_twist (hq : 0 < q) (hm : 0 < M) (hD : 1 ≤ D) (hw : 2*D^2*√D < M)
    (c m n : ℕ) : localCoeff M D 0 q c m n = 0 := by
  exact local_zero hq hm hD hw c m n

/-- The correction vanishes above the cutoff at prime moduli. -/
theorem prime_moduli (hp : q.Prime) (hd : D < q) (M ξ : ℝ) (c m n : ℕ) :
    localCoeff M D ξ q c m n = 0 := by
  exact local_prime hp hd M ξ c m n

/-- Theorem 1.2(i). The exponent 1/80 applies to the quotient of powers on the full triangular range. -/
theorem triangle (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q : ℝ}, 1 ≤ M → 1 ≤ N → 16 ≤ M*N →
      (M*N)^(37/76:ℝ) ≤ M → M ≤ Q → Q^69 ≤ M^54*N^16 →
      ∀ β : ℕ → ℂ, l2 (box N) β ≤ √N →
        measureQ Q (twistedMax M N β) ≤ C*(M*N)^(1+η)*triRate Q M N := by
  exact thm_1_2_i hη

/-- Theorem 1.2(ii). The same saving works on rectangles, under a product cutoff and under either monotone boundary. -/
theorem cumulative_bound (he : 0 < ε) (hd : δ < 15/94*ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ : ℝ}, Distribution M N Q₀ ε → ∀ β : ℕ → ℂ,
      l2 (box N) β ≤ √N →
      cumulative Q₀ (twistedMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (productMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (movingMax M N β) ≤ C*(M*N)^(1-δ) := by
  exact thm_1_2_ii he hd

/-- Untwisted extension after Theorem 1.2. The upper restriction on the length exponent is removed. -/
theorem long_interval (he : 0 < ε) (hd : δ < 15/94*ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ : ℝ},
      1 ≤ M → 1 ≤ N → 1 ≤ Q₀ → 16 ≤ M*N → 37/76+ε ≤ mu0 M N →
      Q₀ ≤ (M*N)^(endpoint (mu0 M N)-ε) → ∀ β : ℕ → ℂ, l2 (box N) β ≤ √N →
      cumulative Q₀ (balancedMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (balancedProductMax M N β) ≤ C*(M*N)^(1-δ) := by
  exact HB.untwisted he hd

/-! ## Free numerators, amplification and completion -/

/-- Theorem 2.1. The numerator and subinterval in each maximum are chosen independently at each modulus. -/
theorem free_numerator {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Q N D : ℝ}, 1 ≤ Q → 1 ≤ N → 0 < D → ∀ β : ℕ → ℂ,
      √(∑ q ∈ box Q, largeMax β N D q ^ 2) ≤
        C*(2*Q*N)^ε * √(Q*N) * l2 (box N) β * freeRate Q N D := by
  simpa only [largeMax_eq] using thm_2_1 he

/-- A single bounded sequence attains the denominator term up to an absolute constant for N = Q. -/
theorem denominator_loss (hd : 2 ≤ D) (hq : D ≤ Q) :
    ∃ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) ∧ l2 (box Q) β ≤ √Q ∧
      Q*√(Q/D)/256 ≤ √(∑ q ∈ box Q, largeMax β Q D q ^ 2) := by
  simpa only [largeMax_eq] using Examples.denominator_lower hd hq

/-- Proposition 2.2, with no logarithmic lower bound on U and a larger absolute constant in the range of H. -/
theorem frequency_blocks {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Q N U H : ℝ}, 1 ≤ Q → 1 ≤ N →
      1 ≤ H → H ≤ U → H ≤ 128*Q*U/N → H ≤ √Q → U ≤ (2*Q*N)^4 →
      ∀ (d : Block) (I : ℕ → ℕ → Finset ℕ) (lam β : ℕ → ℂ),
        d.Valid Q H → (∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) → (∑ n ∈ box N, ‖β n‖^2 ≤ N) →
        (∀ s ∈ box Q, ∀ j ∈ freqs H, Segment N (I s j)) →
      ‖bilinear Q H d I lam β‖ / (Q*N*H) ≤ C*(2*Q*N)^ε * blockRate Q N U H := by
  exact prop_2_2 he

/-- Lemma 5.1. Selection and survivor bound for linear forms of any fixed polynomial height, allowing repeated indices. -/
theorem remove_roots (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X A : ℝ}, 2 ≤ X → 0 ≤ A → 2 * A ≤ X →
    ∀ (S : Finset ι) (F G : ι → ℤ) (u : ℕ → ℤ),
      (∀ i ∈ S, |(F i : ℝ)| ≤ X ^ K ∧ |(G i : ℝ)| ≤ X ^ K) →
    ∃ E : ℕ → Finset ι, (∀ a, Selected S F G (u a) a (E a)) ∧
      (∀ a ∈ box A, ((E a).card : ℝ) ≤ C * X ^ ε) ∧
      ∀ E' : ℕ → Finset ι, (∀ a ∈ box A, Selected S F G (u a) a (E' a)) →
        ∑ a ∈ box A, cost (others S F G (E' a)) F G (u a) a ≤
          C * X ^ ε * A * S.card := by
  exact lemma_5_1 K he

/-- Lemma 5.2. The two alternatives cover a selected rational root and identically vanishing forms. -/
theorem count_lists (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X U H : ℝ}, 2 ≤ X → H ≤ X →
      ∀ (s : Finset Tr) (J : ℕ → ℤ), Feasible s U H J →
        (∀ t ∈ s, |(J t.v : ℝ)| ≤ X^K) →
      ∀ (P D : ℤ), D ≠ 0 → |(P : ℝ)| ≤ X^K → |(D : ℝ)| ≤ X^K →
      ∀ T : Finset List4,
        (T ⊆ quads (s.filter (admiss P D)) ∧ (∀ w ∈ T, P * F w + D * G w = 0) ∨
         T ⊆ quads s ∧ (∀ w ∈ T, F w = 0 ∧ G w = 0)) →
        (T.card : ℝ) ≤ C * X^ε * U^2 * H^2 := by
  exact List4.lemma_5_2 K he

/-- The classical Weil–Estermann estimate used for completion. Both coefficients may be nonunits. -/
theorem complete_sum (q : ℕ) [NeZero q] (a b : ℤ) :
    ‖∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((b:ZMod q) * (x : ZMod q) + (a:ZMod q) * (↑x⁻¹ : ZMod q))‖ ≤
      (q.divisors.card : ℝ) * √(q:ℝ) * √(q.gcd (a.gcd b)) := by
  exact Kl.estermann q a b

/-- Lemma 6.1. Integrated fourth moment with arbitrary finite shared index set and admissible rows. -/
theorem fourth_moment {ι : Type*} {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X A B W U H R : ℝ}, 2 ≤ X → 0 < B → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ {S : Finset Tr} {s : Finset ℕ} (Z : Finset ι) (Y : ι → Rows),
    (∀ j ∈ Z, Batch S s (Y j) X A B W U H R) →
    ∑ a ∈ s, ∑ b ∈ box B, ∑ j ∈ Z, (∫ x in (0:ℝ)..1, ‖poly S ((Y j a).entry b) x‖^4) ≤
      C * X^ε * (A*B * Z.card * term6 A B W U H R) := by
  exact lemma_6_1_integral he

/-! ## Comparison of cutoffs and Fourier weights -/

/-- Proposition 11.1. The conductor cutoff reaches exponent 15/608 with no additional power error. -/
theorem transfer {F : ℝ} {z : Data} (h : Distribution M N Q 0)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ))
    (hd : (M*N)^(1/16:ℝ) ≤ D) (hd' : D ≤ M*N)
    (hz : z.Ok M N Q) {u : Region} (hu : u.Ok M N Q) :
    rms Q (fun q => Csum z u F q - Hsum z u D q) ≤
      logarithm (M*N)^8 * (M*N) *
        (1/√F + √((1+Q/M)*D/N)) := by
  exact Conduct.prop_11_1 h hf hf' hd hd' hz hu

/-- Balanced example of Section 11. The second error term saves a quarter of σ. -/
theorem balanced_cost (hx : 1 ≤ X) (hq : 1 ≤ Q) (hQ : Q ≤ X^(35/69:ℝ)) (σ : ℝ) :
    √((1+Q/√X)*X^(1/2-1/138-σ/2)/√X) ≤ √2*X^(-σ/4) := by
  exact balanced_term hx hq hQ σ

/-- Every frequency left in the balanced additive tail has small gcd. -/
theorem remaining_frequencies (hx : 1 ≤ X) (hs : 2 ≤ X^(σ/2)) (hq : 1 ≤ Q)
    (hQ : Q ≤ X^(35/69:ℝ)) (h : q ∈ box Q)
    (hk : k ∈ highSet (X^(1/2-1/138-σ/2)) q) :
    (q.gcd k : ℝ) < X^(1/69+σ) := by
  exact balanced_tail hx hs hq hQ h hk

open Weights MeasureTheory AddCircle
variable {B T ρ : ℝ}

/-- The L¹ norm of the trigonometric polynomial bounds the cost of a representing complex measure. -/
theorem fourier_inversion (M : ℝ) (α : ℕ → ℂ) :
    FourierNorm M (∫ x, ‖density M α x‖ ∂haarAddCircle) α := by
  exact fourier_l1 M α

/-- Theorem 12.1, cutoff estimate for both shapes, with the exponent 15/608 on the conductor. -/
theorem fourier_weights (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ ε F A : ℝ} {mode : Bool} {z : Data} {u : Region},
      0 ≤ ε → Distribution M N Q₀ ε →
      1 ≤ F → F ≤ (M*N)^(15/608:ℝ) → Valid mode M N Q₀ A z u →
      Weights.cost z u Q₀ F ≤ M*N * (C * A * (M*N)^(-saving mode (omega0 M N Q₀)+η)
        + logarithm (M*N)^10 / √F) := by
  exact thm_12_1_cut hη

/-- Theorem 12.1, full discrepancy at F = 1. A specified finite order of interval cancellation on either factor suffices. -/
theorem restoration (hη : 0 < η) (hb : 0 < B) (ht : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ ε A : ℝ} {mode : Bool} {z : Data} {u : Region},
      0 ≤ ε → Distribution M N Q₀ ε → Valid mode M N Q₀ A z u →
      A ≤ (M*N)^(saving mode (omega0 M N Q₀)-η) →
      smallTwists z M N Q₀ (ell (M*N)^moduli B) (accuracy (M*N) B T) →
      Weights.cost z u Q₀ 1 ≤ C * (M*N) / ell (M*N)^B := by
  exact thm_12_1_sw hη hb ht

/-- Arbitrarily large counterexamples to any further fixed power of F, even with an arbitrary fixed logarithmic loss. -/
theorem conductor_loss {κ : ℝ} (hk : 0 < κ) (hb : 0 < B) (ht : 0 < T) (X₀ : ℝ) :
    ∃ (M F A : ℝ) (z : Data) (u : Region),
      X₀ < M*M ∧ Distribution M M M (1/138) ∧
      1 ≤ F ∧ F ≤ (M*M)^(1/64:ℝ) ∧ Valid false M M M A z u ∧
      (∀ r, z.α r = z.β) ∧ (∀ n, ‖z.β n‖ ≤ 1) ∧
      T*(M*M)*(A*(M*M)^(-omega0 M M M+1/320) + ell (M*M)^B/F^(1/2+κ)) <
        Weights.cost z u M F := by
  exact Weights.sharpness hk hb ht X₀

/-- Corollary 12.2. Uniform interval cancellation is equivalent both to unrestricted pure phase estimates and to the rational tests alone. -/
theorem converse {w : ι → Sample} (he : 0 < ε) (hr : 0 < ρ)
    (h : ∀ i, Distribution (w i).M (w i).N (w i).Q₀ ε ∧
      l2 (box (w i).N) (w i).β ≤ √(w i).N ∧ ((w i).M*(w i).N)^ρ ≤ (w i).Q₀) :
    (UniformSW w ↔ UniformPure w) ∧ (UniformSW w ↔ UniformProbes w) := by
  exact cor_12_2 he hr h

/-! ## Long free factors in the prime identity -/

open HB
variable {x α θ : ℝ}

/-- Heath-Brown’s identity, including the real truncation endpoint, with convolution in the arithmetic function ring. -/
theorem prime_identity (hk : 0 < k) (hx : 0 ≤ x) (hn : (n:ℝ) ≤ 2*x) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ range k, sign k j * row (truncation x k) j n := by
  exact HB.identity hk hx hn

/-- Power savings for every allowed selection, including the additional range reached by direct counting. -/
theorem free_factor_rate (k : ℕ) (h0 : 0 ≤ α) (ha : α ≤ 1) (ht : 0 < θ)
    (hd : 0 < δ) (hg : δ < HB.rate α θ) : Saving k α θ δ := by
  exact HB.quantitative k h0 ha ht hd hg

/-- Corollary 13.1. All boxes recover the von Mangoldt function. The distribution estimate applies only to selections with a long free variable. -/
theorem long_free_factors (hk : 2 ≤ k) (ha : 37/76 < α) (ha' : α < 1) (ht : 0 < θ)
    (ht' : θ < (16+38*α)/69) :
    (∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, (n:ℝ) ≤ 2*x →
      sequence x k (boxes x) n = ArithmeticFunction.vonMangoldt n) ∧
    ∃ δ : ℝ, 0 < δ ∧ Saving k α θ δ := by
  exact HB.cor_13_1 hk ha ha' ht ht'

end FreeNumerator.Paper
