module

public import FreeNumerator.Accumulation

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


def ell (X : ℝ) := Real.log (2*X)

lemma ell_one (hx : 16 ≤ X) : 1 ≤ ell X := by
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at hh
    linarith
  have h := Real.log_le_log (by norm_num) (by linarith : (2:ℝ)*2 ≤ 2*X)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  unfold ell; linarith

lemma ell_pos (hx : 16 ≤ X) : 0 < ell X := zero_lt_one.trans_le (ell_one hx)

/-- A bound for the whole range, including the initial compact part. -/
theorem ell_power (ha : 0 < A) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X → ell X^A ≤ C*X^ε := by
  let d := ε/A
  have hd : 0 < d := by unfold d; positivity
  let C := (2^d/d)^A
  refine ⟨max C 1,le_max_right ..,fun X hx => ?_⟩
  have hp : 0 < X := by linarith
  have hh : ell X ≤ 2^d/d * X^d := (log_le_rpow_div (by positivity) hd).trans_eq
    (by rw [Real.mul_rpow (by norm_num) hp.le]; ring)
  refine (rpow_le_rpow (ell_pos hx).le hh ha.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← rpow_mul hp.le,
    show d*A=ε by unfold d; field_simp]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

lemma scaled_log (X : ℝ) : logarithm X = 2^21*ell X := rfl

def removal (X B : ℝ) := min ((ell X^(B+10))^2) (X^(1/64:ℝ))
def order (B : ℝ) := 5*B+45
def splitAt (X B : ℝ) := (ell X ^ order B)^2
def accuracy (X B T : ℝ) := T / ell X ^ (3*order B)
def moduli (B : ℝ) := 2*(B+10)+2*order B

lemma removal_one (hb : 0 < B) (hx : 16 ≤ X) : 1 ≤ removal X B :=
  le_min (one_le_pow₀ (one_le_rpow (ell_one hx) (by positivity)))
    (one_le_rpow (by linarith) (by norm_num))

lemma removal_u (hx : 16 ≤ X) (B : ℝ) : removal X B ≤ X^(15/608:ℝ) :=
  original_window (by linarith) (min_le_right ..)

lemma split_pos (hx : 16 ≤ X) (B : ℝ) : 0 < splitAt X B := by
  have := ell_pos hx; unfold splitAt; positivity

lemma allowed (hx : 16 ≤ X) (B : ℝ) :
    removal X B * splitAt X B ≤ ell X ^ moduli B := by
  have h := ell_pos hx
  refine (mul_le_mul_of_nonneg_right (min_le_left ..) (split_pos hx B).le).trans (le_of_eq ?_)
  unfold splitAt moduli
  rw [rpow_add h (2*(B+10)) _,mul_comm (2:ℝ) (B+10),mul_comm (2:ℝ) (order B),
    rpow_mul h.le,rpow_mul h.le,rpow_two,rpow_two]

lemma remove_cost (hx : 16 ≤ X) {C : ℝ} (hc : 1 ≤ C)
    (he : ell X^(B+10) ≤ C*X^(1/128:ℝ)) :
    logarithm X^10 / √(removal X B) ≤ ((2^21)^10*C) / ell X^B := by
  have hp : 0 < X := by linarith
  have ht := ell_pos hx
  have hh : ell X^(B+10) ≤ C*√(removal X B) := by
    unfold removal
    rcases min_choice ((ell X^(B+10))^2) (X^(1/64:ℝ)) with h|h
    · rw [h,Real.sqrt_sq (by positivity)]
      exact le_mul_of_one_le_left (by positivity) hc
    · rw [h,Real.sqrt_eq_rpow,← rpow_mul hp.le,
        show (1/64:ℝ)*(1/2)=1/128 by norm_num]
      exact he
  rw [rpow_add ht,rpow_ofNat] at hh
  have hr : 0 < removal X B := by unfold removal; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity),scaled_log,mul_pow]
  exact le_trans (le_of_eq (by ring : ((2:ℝ)^21)^10*ell X^10*ell X^B =
    ((2:ℝ)^21)^10*(ell X^B*ell X^10))) ((mul_le_mul_of_nonneg_left hh
      (by positivity)).trans_eq (by ring))

lemma first_cost (hx : 16 ≤ X) (ha' : A ≤ X^(δ-η))
    {C : ℝ} (hc : 0 ≤ C) (he : ell X^B ≤ T * X^(η/2)) :
    C * A * X^(-δ + η/2) ≤ C*T / ell X^B := by
  have hp : 0 < X := by linarith
  have ht := ell_pos hx
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha' hc) (by positivity)) he (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  calc
    _ = C*T*(X^(δ-η)*X^(-δ+η/2)*X^(η/2)) := by ring
    _ = _ := by rw [← rpow_add hp,← rpow_add hp,show δ-η+(-δ+η/2)+η/2=0 by ring,
      rpow_zero,mul_one]

lemma exact_loss (hx : 16 ≤ X) (B T : ℝ) :
    loss (splitAt X B) (accuracy X B T) = (T+2)/ell X^order B := by
  have he := ell_pos hx
  rw [loss,splitAt,accuracy,mul_comm (3:ℝ),rpow_mul he.le,rpow_ofNat,
    Real.sqrt_sq (by positivity)]
  field_simp

theorem restore_cost (hx : 16 ≤ X) (ht : 0 ≤ T) (B : ℝ) :
    logarithm X^5 * (removal X B)^2 * (2*loss (splitAt X B) (accuracy X B T)*X) ≤
      X * (((2^21)^5*2*(T+2))/ell X^B) := by
  have he := ell_pos hx
  have hp : 0 < X := by linarith
  have hf : 0 ≤ removal X B := by unfold removal; positivity
  have hv : ell X^order B = ell X^5 * ((ell X^(B+10))^2)^2 * ell X^B := by
    rw [← rpow_mul_natCast he.le,← rpow_mul_natCast he.le,
      ← rpow_natCast (ell X) 5,← rpow_add he,← rpow_add he]
    congr 1; unfold order; push_cast; ring
  rw [scaled_log,mul_pow,exact_loss hx,hv]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf (min_le_left ..) 2)
      (by positivity)) (by positivity)) ?_
  exact le_of_eq (by field_simp)
