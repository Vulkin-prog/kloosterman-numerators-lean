module

public import FreeNumerator.ManyMultiples

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Examples
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}



lemma next_power (hd : 2 ≤ D) :
    ∃ j : ℕ, 0 < j ∧ 4 ≤ ((2^j:ℕ):ℝ) ∧ D < ((2^j:ℕ):ℝ) ∧ ((2^j:ℕ):ℝ) ≤ 2*D := by
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near (by linarith : 1 ≤ D) (by norm_num : (1:ℝ) < 2)
  have he : 2 ≤ (2:ℝ)^j := by
    cases j
    · norm_num at h2; linarith
    rename_i i
    rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]
  refine ⟨j+1,by omega,?_⟩
  push_cast
  rw [pow_succ] at h2 ⊢
  exact ⟨by linarith,h2,by linarith⟩

lemma sample_lower (hd : 2 ≤ D) (hq : D ≤ Q) (hj : 0 < j)
    (h4 : 4 ≤ ((2^j:ℕ):ℝ)) (hl : D < ((2^j:ℕ):ℝ)) (hu : ((2^j:ℕ):ℝ) ≤ 2*D) :
    Q*√(Q/D)/256 ≤ √(∑ q ∈ box Q, freeMax (coherent (2^j)) Q D q ^ 2) := by
  let d := 2^j
  let R := Q/(d:ℝ)
  let f := freeMax (coherent d) Q D
  have hp : 0 < Q := by linarith
  have hd' : 0 < D := by linarith
  have hdp : 0 < d := by unfold d; positivity
  have hr : 1/2 ≤ R := (le_div_iff₀ (by positivity)).mpr (by unfold d; linarith)
  have hi : Q/D ≤ 2*R := by
    rw [show 2*R = 2*Q/(d:ℝ) by unfold R; rw [mul_div_assoc]]
    rw [div_le_div_iff₀ hd' (by positivity)]
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hm (k : ℕ) (hk : k ∈ box R) : Q/4 ≤ ratio k * f (k*d) := by
    have hg := le_box (by linarith) hk
    have he : (k:ℝ)*d ≤ 2*Q := by
      rw [← le_div_iff₀ (by positivity),mul_div_assoc]; exact hg
    apply at_multiple (pos_box hk) hj hl.le
    push_cast
    have h : (4:ℝ) ≤ d := h4
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  have he := (mean_square hr hp.le
    (f := fun k => f (k*d)) (fun k _ => Maximum.nonneg _ _ _ _) hm).trans
    (multiple_sq hdp hp.le f)
  refine le_sqrt_of_sq_le (le_trans ?_ he)
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg Q)]

/-- A constant-factor lower bound for the denominator term of Theorem 2.1.
It holds for every real cutoff 2 ≤ D ≤ Q, with one common 1-bounded
sequence of norm at most √Q. There is no subpower or logarithmic loss. -/
theorem denominator_lower (hd : 2 ≤ D) (hq : D ≤ Q) :
    ∃ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) ∧ l2 (box Q) β ≤ √Q ∧
      Q*√(Q/D)/256 ≤ √(∑ q ∈ box Q, freeMax β Q D q ^ 2) := by
  obtain ⟨j,hj,h4,hl,hu⟩ := next_power hd
  exact ⟨coherent (2^j),coherent_bound _,coherent_norm (hd.trans hq) hj,
    sample_lower hd hq hj h4 hl hu⟩
