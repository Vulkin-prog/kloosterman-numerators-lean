module

public import FreeNumerator.Fourth
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open PrimeVariance intervalIntegral

theorem integral_phase (n : ℤ) :
    (∫ x in (0:ℝ)..1, phase (n*x)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  let c : ℂ := ((n:ℝ):ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by exact_mod_cast hn))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have e (x : ℝ) : phase (n*x) = Complex.exp (c*x) := by
    rw [phase,Complex.ofReal_mul,mul_right_comm]
  have he : Complex.exp c = 1 := phase_eq_one.mpr ⟨n,rfl⟩
  simp_rw [e]
  rw [integral_exp_mul_complex hc]
  simp [he,hn]

theorem parseval (T : Finset ℤ) (f : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖∑ j ∈ T, f j * phase (j*x)‖^2) = ∑ j ∈ T, ‖f j‖^2 := by
  let c (p : ℤ × ℤ) := f p.1 * conj (f p.2)
  let d (p : ℤ × ℤ) := p.1 - p.2
  have ex (x : ℝ) : ((‖∑ j ∈ T, f j * phase (j*x)‖^2:ℝ):ℂ) =
      ∑ p ∈ T ×ˢ T, c p * phase (d p * x) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [c,d]
    rw [Int.cast_sub,sub_mul,phase_sub,map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_ofReal,Complex.ofReal_sum]
  simp_rw [ex]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_phase]
    rw [sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi]
    · simp [c,d,Complex.mul_conj']
    · intro j _ hj
      simp [d,sub_eq_zero,Ne.symm hj]
  · intro p _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

theorem Window.moment_eq {S : Finset Tr} {U H R : ℝ} (h : Window S U H R) (f : Tr → ℂ) :
    moment S f R = ∫ x in (0:ℝ)..1, ‖poly S f x‖^4 := by
  rw [moment,← parseval]
  apply integral_congr
  intro x _
  dsimp
  rw [← h.square,norm_pow,← pow_mul]

/-- Fourth moment on the circle, with normalized Lebesgue measure. -/
theorem lemma_6_1_integral {ι : Type*} {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X A B W U H R : ℝ}, 2 ≤ X → 0 < B → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ {S : Finset Tr} {s : Finset ℕ} (Z : Finset ι) (Y : ι → Rows),
    (∀ j ∈ Z, Batch S s (Y j) X A B W U H R) →
    ∑ a ∈ s, ∑ b ∈ box B, ∑ j ∈ Z, (∫ x in (0:ℝ)..1, ‖poly S ((Y j a).entry b) x‖^4) ≤
      C * X^ε * (A*B * Z.card * term6 A B W U H R) := by
  obtain ⟨C,hC,h⟩ := lemma_6_1 (ι := ι) he
  refine ⟨C,hC,?_⟩
  intro X A B W U H R hx hb ha hw hr S s Z Y hy
  refine le_trans (le_of_eq ?_) (h hx hb ha hw hr Z Y hy)
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun j hj => ((hy j hj).win.moment_eq _).symm
