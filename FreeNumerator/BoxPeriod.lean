module

public import FreeNumerator.Period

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



open Weights

lemma period_length (hy : 0 ≤ Y) (hq : 0 < q) :
    periods Y q * q ≤ (box Y).card ∧ (box Y).card ≤ periods Y q * q + q := by
  have ha := Nat.floor_le hy
  have hb := Nat.lt_floor_add_one Y
  have h1 := (le_div_iff₀ (by positivity : 0 < (q:ℝ))).mp
    (show (periods Y q:ℝ) ≤ Y/q from Nat.floor_le (by positivity))
  have h2 := (div_lt_iff₀ (by positivity : 0 < (q:ℝ))).mp
    (show Y/q < (periods Y q:ℝ)+1 from Nat.lt_floor_add_one _)
  have he : ⌊Y⌋₊+periods Y q*q ≤ ⌊2*Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hh : ⌊2*Y⌋₊ < ⌊Y⌋₊+periods Y q*q+q+1 :=
    (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
  rw [box,Nat.card_Ioc]; omega

lemma residual_period [NeZero q] (hy : 0 ≤ Y) (g : ZMod q → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖(∑ m ∈ box Y, g m) - (periods Y q:ℂ)*∑ a, g a‖ ≤ q := by
  obtain ⟨a,ha⟩ := (Segment.all Y).ap.sum (by decide : 0 < 1) (fun n => g n)
  simp only [mul_one] at ha
  obtain ⟨h1,h2⟩ := period_length hy (NeZero.pos q)
  let r := (box Y).card - periods Y q*q
  have hr : r ≤ q := by unfold r; omega
  rw [ha,show (box Y).card = periods Y q*q+r from (Nat.add_sub_of_le h1).symm,
    sum_range_add,many_runs _ _ g,add_sub_cancel_left]
  refine (norm_sum_le ..).trans ?_
  exact (sum_pos_bound (fun _ _ => hg _)).trans (by rw [card_range,mul_one]; exact Nat.cast_le.mpr hr)

theorem real_period [NeZero q] (hy : 0 ≤ Y) (g : ZMod q → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖(∑ m ∈ box Y, g m) - (Y:ℂ)/q * ∑ a, g a‖ ≤ 2*q := by
  have h : ‖∑ a, g a‖ ≤ q :=
    (norm_sum_le ..).trans ((sum_pos_bound fun _ _ => hg _).trans_eq (by simp))
  have hp := NeZero.pos q
  have hK : ‖(Y:ℂ)/q - periods Y q‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h1 : (periods Y q:ℝ) ≤ Y/q := Nat.floor_le (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [show Y/q < (periods Y q:ℝ)+1 from Nat.lt_floor_add_one _]
  have he := mul_le_mul hK h (norm_nonneg _) zero_le_one
  rw [← norm_mul,sub_mul,one_mul] at he
  rw [show (2:ℝ)*q=q+(q:ℝ) by ring]
  refine le_trans ?_ (add_le_add (residual_period hy g hg) he)
  exact le_trans (le_of_eq (congrArg norm (sub_sub_sub_cancel_right _ _ _).symm)) (norm_sub_le ..)
