module

public import FreeNumerator.Period

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}


open MeasureTheory
open scoped ENNReal

theorem atoms {ι : Type*} (s : Finset ι) (w : ι → ℂ) (t : ι → ℝ)
    (hw : ∑ i ∈ s, ‖w i‖ ≤ A)
    (h : ∀ m ∈ box M, α m = ∑ i ∈ s, w i * phase (m*t i)) : FourierNorm M A α := by
  let ν (i : ι) : Charge := VectorMeasure.dirac ((t i):Torus) (w i)
  have he : (∑ i ∈ s, ν i).variation Set.univ ≤ ENNReal.ofReal A := by
    refine le_trans (VectorMeasure.variation_finsetSum_le s ν Set.univ)
      (le_trans ?_ (ENNReal.ofReal_le_ofReal hw))
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp [ν,ofReal_norm]
  have hi : IsFiniteMeasure (∑ i ∈ s, ν i).variation := ⟨he.trans_lt ENNReal.ofReal_lt_top⟩
  have ha := (sum_nonneg fun _ _ => norm_nonneg _).trans hw
  refine ⟨_,hi,(ENNReal.toReal_le_of_le_ofReal ha he),?_⟩
  intro m hm
  have hν (i : ι) (_ : i ∈ s) : (ν i).Integrable (character m) := by
    have hc : Continuous (character m) := (AddCircle.fourier (m:ℤ)).continuous
    unfold ν
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h m hm,VectorMeasure.integral_finsetSum_vectorMeasure hν]
  exact sum_congr rfl fun i _ => by simp [ν,character_coe,mul_comm]

/-- Normalized additive coefficients of the conjugate of g. -/
def coeff (q : ℕ) [NeZero q] (g : ZMod q → ℂ) (k : ℕ) :=
  conj (∑ x, g x * ch q ((k:ZMod q)*x)) / (q:ℂ)

theorem recover [NeZero q] (g : ZMod q → ℂ) (m : ℕ) :
    conj (g m) = ∑ k ∈ range q, coeff q g k * phase (m*((k:ℝ)/q)) := by
  have hq := NeZero.pos q
  change _ = ∑ k ∈ range q, coeff q g k * ray q k m
  have he : ∑ k ∈ range q, conj (ray q k m)*(∑ x, g x * ch q ((k:ZMod q)*x)) =
      (q:ℂ)*g m := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have hh (x : ZMod q) :
        ∑ k ∈ range q, conj (ray q k m)*(g x*ch q ((k:ZMod q)*x)) =
        if x = (m:ZMod q) then g x*(q:ℂ) else 0 := by
      simp_rw [mul_left_comm (conj _) (g x),← mul_sum,orth_ray hq,mul_ite,mul_zero]
    simp_rw [hh]
    simp [mul_comm]
  apply_fun conj using (starRingEnd ℂ).injective
  simp only [map_sum,coeff,map_mul,map_div₀,map_natCast,Complex.conj_conj,div_mul_eq_mul_div,
    ← sum_div]
  rw [sum_congr rfl (fun k _ => mul_comm _ (conj (ray q k m))),he]
  field_simp

theorem coeff_l1 [NeZero q] (g : ZMod q → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ k ∈ range q, ‖coeff q g k‖ ≤ √(q:ℝ) := by
  have hp := NeZero.pos q
  have he := spectrum hp univ id g
  simp only [id_eq,sum_filter,sum_ite_eq',mem_univ,ite_true] at he
  have hh : ∑ x, ‖g x‖^2 ≤ (q:ℝ) := by
    have hh := sum_pos_bound (S := univ) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hg x) 2)
    simpa [ZMod.card] using hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  refine sum_sq_bound.trans ?_
  simp only [coeff,norm_div,Complex.norm_conj,Complex.norm_natCast,div_pow,← sum_div,
    he,card_range]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity)).trans_eq (by ring)

theorem periodic_norm [NeZero q] (M : ℝ) (g : ZMod q → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    FourierNorm M (√(q:ℝ)) (fun m => conj (g m)) :=
  atoms (range q) (coeff q g) (fun k : ℕ => (k:ℝ)/q) (coeff_l1 g hg) (fun _ _ => recover g _)
