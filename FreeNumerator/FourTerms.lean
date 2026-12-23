module

public import FreeNumerator.Bundles
public import FreeNumerator.Residues

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

def fourth {α : Type*} (f : α → ℂ) (z : Quad α) :=
  (f z.1.1 * f z.1.2) * conj (f z.2.1 * f z.2.2)

lemma fourth_mul {α : Type*} (f g : α → ℂ) (z : Quad α) :
    fourth (fun x => f x * g x) z = fourth f z * fourth g z := by
  simp only [fourth,map_mul]; ring

lemma fourth_ite {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℂ) (z : Quad α) :
    fourth (fun x => if P x then f x else 0) z =
      if (P z.1.1 ∧ P z.1.2) ∧ (P z.2.1 ∧ P z.2.2) then fourth f z else 0 := by
  by_cases a : P z.1.1 <;> by_cases b : P z.1.2 <;> by_cases c : P z.2.1 <;>
    by_cases d : P z.2.2 <;> simp [fourth,a,b,c,d]

namespace List4
variable {a : ℕ} {w : List4}

lemma fourth_norm {f : Tr → ℂ} (h : ∀ t ∈ parts w, ‖f t‖ ≤ 1) : ‖fourth f w‖ ≤ 1 := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := all_parts.mp h
  simp only [fourth,norm_mul,Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul
    (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
    (mul_le_mul h3 h4 (norm_nonneg _) zero_le_one)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)

lemma fourth_eq {f g : Tr → ℂ} (h : ∀ t ∈ parts w, f t = g t) :
    fourth f w = fourth g w := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := all_parts.mp h
  rw [fourth,fourth,h1,h2,h3,h4]

def J (k : ℤ) (w : List4) := k * F w + G w
def num (k : ℤ) (t : Tr) := t.r * (k + (t.h:ℤ))

lemma form_num (k : ℤ) (w : List4) : form (num k) w = J k w := by
  rw [show num k = val k 1 by funext t; simp [num,val],form_eq,one_mul]; rfl

def partsum (a : ℕ) (g : Tr → ℤ) (t : Tr) : ZMod a := (g t : ZMod a) * (t.v : ZMod a)⁻¹

set_option maxHeartbeats 600000 in
lemma clear (g : Tr → ℤ) (hv : (V w).Coprime a) :
    partsum a g w.1.1 + partsum a g w.1.2 -
        (partsum a g w.2.1 + partsum a g w.2.2) =
      (form g w : ZMod a) * (V w : ZMod a)⁻¹ := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := all_parts.mp (V_cop.mp hv)
  have he {t : Tr} (h : t.v.Coprime a) :
      partsum a g t * (t.v : ZMod a) = (g t : ZMod a) := by
    rw [partsum,mul_assoc,inv_mul_of_unit _ ((isUnit_iff_coprime ..).mpr h),mul_one]
  have h := (isUnit_iff_coprime ..).mpr hv
  apply h.mul_right_cancel
  rw [mul_assoc (form g w : ZMod a),inv_mul_of_unit _ h,mul_one]
  unfold V form
  push_cast
  linear_combination
    ((w.1.2.v:ZMod a)*w.2.1.v*w.2.2.v) * he (t := w.1.1) h1 +
    ((w.1.1.v:ZMod a)*w.2.1.v*w.2.2.v) * he (t := w.1.2) h2 -
    ((w.1.1.v:ZMod a)*w.1.2.v*w.2.2.v) * he (t := w.2.1) h3 -
    ((w.1.1.v:ZMod a)*w.1.2.v*w.2.1.v) * he (t := w.2.2) h4

def tone (a : ℕ) (k : ℤ) (c : ZMod a) (b : ℕ) (t : Tr) :=
  ch a (c * partsum a (num k) t * (b:ZMod a)⁻¹)

/-- Identity (5.4) in the coefficient convention of the paper. -/
theorem four_tones (hv : (V w).Coprime a) (k : ℤ) (c : ZMod a) (b : ℕ) :
    fourth (tone a k c b) w =
      ch a ((J k w : ZMod a) * (c * (V w : ZMod a)⁻¹) * (b:ZMod a)⁻¹) := by
  unfold fourth tone
  rw [← ch_add,← ch_add,← ch_sub,← form_num]
  congr 1
  rw [← add_mul,← add_mul,← sub_mul,← mul_add,← mul_add,← mul_sub,clear _ hv]
  ring
