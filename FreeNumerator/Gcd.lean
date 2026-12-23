module

public import FreeNumerator.Basic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {ι : Type*} {S : Finset ℕ} {X A L : ℝ} {a d : ℕ} {j : ℤ}

def ng (a : ℕ) (j : ℤ) := Nat.gcd a j.natAbs

lemma ng_dvd (a : ℕ) (j : ℤ) : (ng a j : ℤ) ∣ j :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)

lemma ng_mem (ha : 0 < a) (j : ℤ) : ng a j ∈ a.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, ha.ne'⟩

lemma ng_pos (ha : 0 < a) (j : ℤ) : 0 < ng a j :=
  Nat.pos_of_mem_divisors (ng_mem ha j)

/-- An incidence estimate. The normalization is by the actual upper bound on the moduli. -/
theorem sum_dvd_weight (hs : ∀ a ∈ S, 0 < a ∧ (a : ℝ) ≤ X)
    (hx : 0 ≤ X) (hj : j ≠ 0) :
    ∑ a ∈ S, ∑ d ∈ a.divisors, (if (d : ℤ) ∣ j then (d : ℝ) else 0)
      ≤ (j.natAbs.divisors.card : ℝ) * X := by
  have he (a : ℕ) (ha : a ∈ S) :
      ∑ d ∈ a.divisors, (if (d : ℤ) ∣ j then (d : ℝ) else 0) =
        ∑ d ∈ j.natAbs.divisors, (if d ∣ a then (d : ℝ) else 0) := by
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext d
    simp [Nat.mem_divisors, (hs a ha).1.ne', Int.natCast_dvd, hj, and_comm]
  rw [sum_congr rfl he, sum_comm]
  apply sum_pos_bound
  intro d hd
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] using
    (show (∑ _a ∈ S with d ∣ _a, (d : ℝ)) ≤ X by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact multiples_bound hs hx (Nat.pos_of_mem_divisors hd))

theorem sum_ng (hs : ∀ a ∈ S, 0 < a ∧ (a : ℝ) ≤ X)
    (hx : 0 ≤ X) (hj : j ≠ 0) :
    (∑ a ∈ S, (ng a j : ℝ)) ≤ (j.natAbs.divisors.card : ℝ) * X := by
  refine le_trans (sum_le_sum ?_) (sum_dvd_weight hs hx hj)
  intro a ha
  have h := single_le_sum (f := fun d : ℕ => if (d : ℤ) ∣ j then (d : ℝ) else 0)
    (fun d _ => by split <;> positivity) (ng_mem (hs a ha).1 j)
  simpa only [ite_eq_left (ng_dvd a j)] using h

theorem sqrt_ng_le (ha : 0 < a) (j : ℤ) : √(ng a j) ≤ (ng a j : ℝ) :=
  (Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast ng_pos ha j) (by decide)⟩

theorem avg_gcd (hA : 0 ≤ A) (hj : j ≠ 0) (ht : (j.natAbs.divisors.card : ℝ) ≤ L) :
    ∑ a ∈ box A, √(ng a j) ≤ L * (2 * A) := by
  calc
    _ ≤ ∑ a ∈ box A, (ng a j : ℝ) := sum_le_sum fun _ ha => sqrt_ng_le (pos_box ha) _
    _ ≤ _ := (sum_ng (fun a ha => ⟨pos_box ha, le_box hA ha⟩) (by positivity) hj).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
