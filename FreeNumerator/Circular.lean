module

public import FreeNumerator.Free
public import Mathlib.Algebra.Order.Round

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


def circ (x : ℝ) := |x - round x|

theorem circ_shift (x : ℝ) (i : ℤ) : circ (x+i) = circ x := by
  rw [circ,circ,round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]

theorem circ_far (x : ℝ) (i : ℤ) : |x - i| ≤ 1/2 → circ x = |x - i| := by
  intro hi
  refine le_antisymm (round_le x i) ?_
  by_cases he : i = round x
  · rw [he]; exact le_rfl
  · have hb : 1 ≤ |(i:ℝ) - round x| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
    unfold circ
    linarith [abs_sub_le (i:ℝ) x (round x),abs_sub_comm (i:ℝ) x]

theorem chord (x : ℝ) : 4*circ x ≤ ‖phase x - 1‖ := by
  let t := x - round x
  have hh : phase t = phase x := by
    rw [show t = x-round x from rfl,phase_sub,phase_eq_one.mpr ⟨round x,rfl⟩,map_one,mul_one]
  have hb : ‖phase t - 1‖ = ‖phase |t| - 1‖ := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,phase_neg]
    conv_rhs => rw [← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj]
  rw [← hh,hb]
  have ht : |t| ≤ 1/2 := abs_sub_round x
  have hp := Real.pi_pos
  have he : phase |t| = Complex.exp (Complex.I * ((2*(Real.pi*|t|):ℝ):ℂ)) := by
    unfold phase; push_cast; congr 1; ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs]
  have ha := mul_le_sin (by positivity : 0 ≤ Real.pi*|t|) (by nlinarith)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at ha
  change 4*|t| ≤ _
  exact le_trans (by linarith : 4*|t| ≤ 2*Real.sin (Real.pi*|t|)) (le_abs_self _)

theorem geometric (hj : Segment M J) (x : ℝ) :
    ‖∑ m ∈ J, phase (m*x)‖ * (2*circ x) ≤ 1 := by
  obtain ⟨i,hi⟩ := hj.ap.sum (by decide : 0 < 1) (fun m => phase (m*x))
  simp only [mul_one,Nat.cast_add,add_mul,phase_add,phase_nat_mul,← mul_sum] at hi
  simp_rw [phase_nat_mul]
  rw [hi,norm_mul,norm_pow,phase_norm,one_pow,one_mul]
  let S := ∑ m ∈ range J.card, phase x ^ m
  have h : ‖S‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul,show S*(phase x-1) = phase x ^ J.card - 1 from geom_sum_mul _ _]
    refine le_trans (norm_sub_le ..) ?_
    simp [norm_pow]; norm_num
  have hh := (mul_le_mul_of_nonneg_left (chord x) (norm_nonneg S)).trans h
  change ‖S‖ * (2*circ x) ≤ _
  linarith

def waveWeight (q : ℕ) (ξ : ℝ) (J : Finset ℕ) (k : ℕ) :=
  (q:ℂ)⁻¹ * ∑ m ∈ J, phase (m*(ξ - (k:ℝ)/q))

theorem weight_card (hq : 0 < q) (hl : (J.card:ℝ) ≤ P) (ξ : ℝ) (k : ℕ) :
    ‖waveWeight q ξ J k‖ ≤ P/q := by
  rw [waveWeight,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul P]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (by positivity)
  simpa using hl

theorem weight_distance (hq : 0 < q) (hj : Segment M J) (ξ : ℝ) (k : ℕ) :
    ‖waveWeight q ξ J k‖ * (2*q*circ (ξ-(k:ℝ)/q)) ≤ 1 := by
  rw [waveWeight,norm_mul,norm_inv,Complex.norm_natCast]
  convert geometric hj (ξ-(k:ℝ)/q) using 1
  rw [show 2*(q:ℝ)*circ (ξ-(k:ℝ)/q) = q*(2*circ (ξ-(k:ℝ)/q)) by ring,
    mul_assoc,mul_left_comm _ (q:ℝ),inv_mul_cancel_left₀ (by positivity)]
