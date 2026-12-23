module

public import FreeNumerator.Seed
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ}
variable {X Y L A B C : ℝ} {a b d n : ℕ}

/-- Positive integers strictly above the left endpoint and up to the right endpoint. -/
def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊

theorem mem_box (hx : 0 ≤ X) : n ∈ box X ↔ X < n ∧ (n : ℝ) ≤ 2 * X := by
  rw [box, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)]

theorem pos_box (h : n ∈ box X) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1

theorem le_box (hx : 0 ≤ X) (h : n ∈ box X) : (n : ℝ) ≤ 2 * X :=
  ((mem_box hx).mp h).2

theorem card_box (hx : 0 ≤ X) : ((box X).card : ℝ) ≤ 2 * X := by
  rw [box, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

/-- Multiples in any set of positive integers, with no endpoint loss. -/
theorem multiples_bound {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ (a : ℝ) ≤ X)
    (hx : 0 ≤ X) (hd : 0 < d) :
    (d : ℝ) * (s.filter (d ∣ ·)).card ≤ X := by
  let T := s.filter (d ∣ ·)
  have hc : T.card ≤ ⌊X / d⌋₊ := by
    rw [show ⌊X / d⌋₊ = (Ioc 0 ⌊X / d⌋₊).card by rw [Nat.card_Ioc, Nat.sub_zero]]
    apply card_le_card_of_injOn (fun a => a / d)
    · intro a ha
      obtain ⟨ha,hda⟩ := mem_filter.mp ha
      have hh := hs a ha
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hh.1 hda) hd, ?_⟩
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity),
        ← Nat.cast_mul, Nat.div_mul_cancel hda]
      exact hh.2
    · intro a ha b hb he
      simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2, Nat.div_mul_cancel (mem_filter.mp hb).2]
        using congrArg (· * d) (show a / d = b / d from he)
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem sum_pos_bound {f : ι → ℝ} (h : ∀ i ∈ S, f i ≤ X) :
    ∑ i ∈ S, f i ≤ (S.card : ℝ) * X := by
  simpa using sum_le_card_nsmul S f X h

theorem sum_sq_bound {f : ι → ℝ} :
    (∑ i ∈ S, f i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

