module

public import FreeNumerator.Phases
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.VectorMeasure.Integral

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}


open MeasureTheory
open scoped ENNReal

abbrev Torus := AddCircle (1:ℝ)
abbrev Charge := VectorMeasure Torus ℂ
def character (m : ℕ) (x : Torus) := AddCircle.fourier (m:ℤ) x

theorem character_coe (m : ℕ) (x : ℝ) :
    character m (x:Torus) = phase (m*x) := by
  rw [character,AddCircle.fourier_coe_apply,phase]
  push_cast
  ring_nf

/-- A complex measure on the circle, with its actual total variation. -/
def FourierNorm (M A : ℝ) (α : ℕ → ℂ) :=
  ∃ ν : Charge, IsFiniteMeasure ν.variation ∧ ν.variation.real Set.univ ≤ A ∧
    ∀ m ∈ box M, α m = ν.integral (character m) (ContinuousLinearMap.mul ℝ ℂ)

/-- The only consequence of the representation that the application uses. -/
def FourierTest (M A : ℝ) (α : ℕ → ℂ) :=
  ∀ (w : ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ ξ : ℝ, ‖∑ m ∈ box M, w m * phase (m*ξ)‖ ≤ B) →
    ‖∑ m ∈ box M, w m * α m‖ ≤ A*B

theorem integral_mul (ν : Charge) (f : Torus → ℂ) (w : ℂ) :
    ν.integral (fun x => w * f x) (ContinuousLinearMap.mul ℝ ℂ) =
      w * ν.integral f (ContinuousLinearMap.mul ℝ ℂ) := by
  rw [VectorMeasure.integral_eq_setToFun,VectorMeasure.integral_eq_setToFun]
  exact setToFun_smul (dominatedFinMeasAdditive_cbmApplyMeasure
    ν (ContinuousLinearMap.mul ℝ ℂ)) (by intros; simp [VectorMeasure.transpose,mul_left_comm]) w f

theorem FourierNorm.pos {α : ℕ → ℂ} (ha : FourierNorm M A α) : 0 ≤ A := by
  obtain ⟨ν,_,h,_⟩ := ha
  exact measureReal_nonneg.trans h

theorem FourierNorm.test {α : ℕ → ℂ} (ha : FourierNorm M A α) : FourierTest M A α := by
  obtain ⟨ν,hν,hA,he⟩ := ha
  intro w B hb hw
  let G (m : ℕ) (x : Torus) := w m * character m x
  have hg (m : ℕ) (_ : m ∈ box M) : ν.Integrable (G m) := by
    have hc : Continuous (G m) := continuous_const.mul (AddCircle.fourier (m:ℤ)).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh (x : Torus) : ‖∑ m ∈ box M, G m x‖ ≤ B := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [G,character_coe]
    exact hw t
  have hid : ∑ m ∈ box M, w m * α m =
      ν.integral (fun x => ∑ m ∈ box M, G m x) (ContinuousLinearMap.mul ℝ ℂ) := by
    rw [VectorMeasure.integral_finsetSum _ hg]
    exact sum_congr rfl fun m hm => by rw [he m hm,← integral_mul]
  rw [hid]
  have hi := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := ν) (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hh)
  rw [ContinuousLinearMap.opNorm_mul,mul_one,mul_comm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hA hb)

theorem pure_test (M ξ : ℝ) : FourierTest M 1 (fun m => phase (m*ξ)) :=
  fun _ _ _ h => (h ξ).trans (one_mul _).symm.le

theorem pure_norm (M ξ : ℝ) : FourierNorm M 1 (fun m => phase (m*ξ)) := by
  refine ⟨VectorMeasure.dirac (ξ : Torus) (1:ℂ),inferInstance,?_,?_⟩
  · simp [Measure.real]
  · intro m _
    exact (by simp [VectorMeasure.integral_dirac,character_coe])
