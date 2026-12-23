module

public import FreeNumerator.UnitAverage
public import FreeNumerator.Gcd

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod RML.ExpSum.Weil

/-- The first argument is the coefficient of the inverse. -/
def K (q : ℕ) [NeZero q] (a b : ℤ) := kloostermanUnitSum q a b

variable {q d p j : ℕ} [NeZero q] [NeZero d]

theorem int_unit (q : ℕ) (a : ℤ) : IsUnit (a : ZMod q) ↔ a.natAbs.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime,← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha,Int.cast_neg]
    exact ⟨fun h => h.neg,fun h => by simpa using h.neg⟩

theorem flip (a b : ℤ) : K q a b = K q b a := by
  unfold K kloostermanUnitSum
  refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ ?_
  intro x
  change _ = stdAddChar ((a:ZMod q)*(↑x⁻¹ : ZMod q) + (b:ZMod q)*(↑(x⁻¹)⁻¹ : ZMod q))
  rw [inv_inv, add_comm]

theorem inflate [NeZero (d*q)] (a b : ℤ) :
    (q.totient : ℂ) * K (d*q) (d*a) (d*b) =
      ((d*q).totient : ℂ) * K q a b := by
  rw [show K q a b = ∑ x : (ZMod q)ˣ, term a b x by rfl,
    ← sum_units_map (dvd_mul_left q d)]
  congr 1
  unfold K kloostermanUnitSum
  refine sum_congr rfl fun x _ => ?_
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,mul_assoc,← mul_add,cast_char]
  unfold term
  rw [← map_inv,unitsMap_val,unitsMap_val]
  simp only [map_add,map_mul,map_intCast,castHom_apply]

theorem inflate_prime (hp : p.Prime) (hj : 0 < j) [NeZero (p^(j+1))] [NeZero (p^j)]
    (a b : ℤ) : K (p^(j+1)) (p*a) (p*b) = p * K (p^j) a b := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : (p^(j+1)).totient = p * (p^j).totient := by
    rw [Nat.totient_prime_pow hp (by omega),Nat.totient_prime_pow hp hj,Nat.add_sub_cancel,
      ← mul_assoc,← pow_succ',Nat.sub_add_cancel hj]
  have h0 := Nat.totient_pos.mpr (pow_pos hp.pos j)
  apply mul_left_cancel₀ (by exact_mod_cast h0.ne' : ((p^j).totient : ℂ) ≠ 0)
  rw [← mul_assoc,mul_comm _ (p:ℂ),← Nat.cast_mul,← he]
  have hh : ∀ Q : ℕ, ∀ [NeZero Q], Q = p * p^j →
      ((p^j).totient : ℂ) * K Q (p*a) (p*b) = (Q.totient : ℂ) * K (p^j) a b := by
    intro Q _ heq
    subst Q
    exact inflate a b
  exact hh _ (pow_succ' ..)

theorem pp_unit (hp : p.Prime) [NeZero (p^(j+2))]
    (a b : ℤ) (ha : ¬(p : ℤ) ∣ a) {C : ℝ} (hc : 0 ≤ C)
    (hc' : (2 * (rootScale p:ℝ))^2 * rootScale p ≤ C^2) :
    ‖K (p^(j+2)) a b‖ ≤ C * Real.sqrt (p^(j+2) : ℕ) := by
  let t := j/2+1
  let r := j%2
  have he : p^(j+2) = (p^t)^2 * p^r := by
    rw [← pow_mul,← pow_add]; congr 1; unfold t r; omega
  have hr : p^r ∣ p^t := pow_dvd_pow _ (by unfold r t; omega)
  rw [Int.natCast_dvd] at ha
  exact reciprocal_prime_power hp (k := t) rfl he hr _ _
    ((int_unit _ _).mpr ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right _)) hc hc'
