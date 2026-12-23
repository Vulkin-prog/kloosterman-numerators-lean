module

public import FreeNumerator.Phases

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod

variable {q : ℕ} [NeZero q]

def quadratic (a b : ZMod q) : ℂ := ∑ z : ZMod q, stdAddChar (a*z + b*z^2)

/-- A translation orthogonal to the polar form forces the corresponding linear coefficient. -/
theorem critical {a b : ZMod q} (h : quadratic a b ≠ 0) {r : ZMod q} (hr : b*r = 0) :
    a * r = 0 := by
  have he (z : ZMod q) : a * (z+r) + b * (z+r)^2 = a*r + (a*z + b*z^2) := by
    linear_combination (2*z+r)*hr
  have hs : stdAddChar (a*r) * quadratic a b = 1 * quadratic a b := by
    rw [one_mul]
    unfold quadratic
    rw [mul_sum]
    simp_rw [← AddChar.map_add_eq_mul,← he]
    exact Equiv.sum_comp (Equiv.addRight r) (fun z => stdAddChar (a*z+b*z^2))
  exact (char_zero_iff _).mp (mul_right_cancel₀ h hs)

/-- Correlate a quadratic phase with a translate, then use linear orthogonality. -/
theorem quadratic_sq (a b : ZMod q) :
    ‖quadratic a b‖^2 ≤
      ((univ.filter (fun w : ZMod q => 2*b*w = 0)).card : ℝ) * q := by
  let f (z : ZMod q) := stdAddChar (a*z+b*z^2)
  have he (w : ZMod q) : ∑ z, f (z+w) * conj (f z) =
      f w * (if 2*b*w = 0 then (q : ℂ) else 0) := by
    rw [← char_orthogonal, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold f
    rw [← char_sub,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have ha : quadratic a b * conj (quadratic a b) =
      ∑ w : ZMod q, f w * (if 2*b*w = 0 then (q : ℂ) else 0) := by
    simp_rw [← he]
    rw [sum_comm]
    change (∑ z, f z) * conj (∑ z, f z) = _
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul]
    exact congrArg (· * conj (f z)) (Equiv.sum_comp (Equiv.addLeft z) f).symm
  have hh := norm_sum_le (univ : Finset (ZMod q)) (fun w => f w * (if 2*b*w = 0 then (q : ℂ) else 0))
  rw [← ha,norm_mul,Complex.norm_conj,← sq] at hh
  refine hh.trans (le_of_eq ?_)
  rw [← sum_boole, sum_mul]
  apply sum_congr rfl
  intro w _
  unfold f
  split <;> simp [AddChar.norm_apply]
