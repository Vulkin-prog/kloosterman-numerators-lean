module

public import FreeNumerator.Reciprocal

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

/-- A uniform modular phase. The zero-modulus convention keeps sums over natural
indices nondependent. All applications of orthogonality assume a positive modulus. -/
def ch (q : ℕ) (u : ZMod q) : ℂ := if h : q = 0 then 1 else @ZMod.stdAddChar q ⟨h⟩ u

variable {q d n : ℕ}

theorem ch_std [NeZero q] (u : ZMod q) : ch q u = stdAddChar u := by
  simp [ch,NeZero.ne q]

theorem ch_int (hq : 0 < q) (j : ℤ) : ch q j = e q j := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [ch_std,e_std hq]

@[simp] theorem ch_zero (q : ℕ) : ch q 0 = 1 := by
  unfold ch
  split
  · rfl
  · rename_i h; let : NeZero q := ⟨h⟩; rw [AddChar.map_zero_eq_one]

@[simp] theorem ch_norm (q : ℕ) (u : ZMod q) : ‖ch q u‖ = 1 := by
  unfold ch
  split
  · exact norm_one
  · rename_i h; let : NeZero q := ⟨h⟩; exact AddChar.norm_apply _ _

theorem ch_add (q : ℕ) (u v : ZMod q) : ch q (u+v) = ch q u * ch q v := by
  unfold ch
  split
  · simp
  · exact AddChar.map_add_eq_mul _ _ _

theorem ch_sub (q : ℕ) (u v : ZMod q) : ch q (u-v) = ch q u * conj (ch q v) := by
  unfold ch
  split
  · simp
  · rename_i h; let : NeZero q := ⟨h⟩; exact char_sub u v

theorem ch_neg (q : ℕ) (u : ZMod q) : ch q (-u) = conj (ch q u) := by
  simpa only [zero_sub,ch_zero,one_mul] using ch_sub q 0 u

theorem ch_unit (q : ℕ) (u : ZMod q) : ch q u ≠ 0 :=
  fun h => by have h' := ch_norm q u; rw [h,norm_zero] at h'; exact zero_ne_one h'

theorem cop_change {b c : ℕ} (h : b ≡ c [MOD q]) : b.Coprime q ↔ c.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,h.gcd_eq]

theorem inv_change {b c : ℕ} (h : b ≡ c [MOD q]) : (b:ZMod q)⁻¹ = (c:ZMod q)⁻¹ :=
  congrArg Inv.inv ((natCast_eq_natCast_iff ..).mpr h)

def recPhase (q : ℕ) (a : ZMod q) (n : ℕ) :=
  if n.Coprime q then ch q (a*(n:ZMod q)⁻¹) else 0

lemma recPhase_std [NeZero q] (a : ZMod q) (n : ℕ) :
    recPhase q a n = RML.ExpSum.Weil.reciprocalPhase q a (n : ZMod q) := by
  simp [recPhase,RML.ExpSum.Weil.reciprocalPhase,ch_std,isUnit_iff_coprime]

lemma recPhase_norm (q : ℕ) (a : ZMod q) (n : ℕ) : ‖recPhase q a n‖ ≤ 1 := by
  unfold recPhase; split <;> simp
