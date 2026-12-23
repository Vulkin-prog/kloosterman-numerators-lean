module

public import FreeNumerator.CRT

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

variable {q d a v : ℕ} {M : Type*} [AddCommMonoid M]

def units (d : ℕ) := (range d).filter fun v => v.Coprime d
def denom (q a : ℕ) := q / q.gcd a
def numer (q a : ℕ) := a / q.gcd a
def liftNum (q d v : ℕ) := q / d * v

theorem unit_card (d : ℕ) : (units d).card ≤ d :=
  (card_filter_le ..).trans_eq (card_range _)

theorem unit_iff : v ∈ units d ↔ v < d ∧ v.Coprime d := by
  rw [units,mem_filter,mem_range]

theorem den_dvd (q a : ℕ) : denom q a ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
theorem den_pos (hq : 0 < q) (a : ℕ) : 0 < denom q a :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hq)

theorem num_unit (ha : a < q) : numer q a ∈ units (denom q a) := by
  have hq : 0 < q := by omega
  exact unit_iff.mpr ⟨Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_left ..) ha,
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a hq)).symm⟩

theorem num_frac (hq : 0 < q) (a : ℕ) :
    (a:ℝ)/q = (numer q a:ℝ) / denom q a := by
  have hg := Nat.gcd_pos_of_pos_left a hq
  rw [numer,denom,Nat.cast_div_charZero (Nat.gcd_dvd_right ..),
    Nat.cast_div_charZero (Nat.gcd_dvd_left ..)]
  field_simp

theorem lift_num (hq : 0 < q) (a : ℕ) : liftNum q (denom q a) (numer q a) = a := by
  have hh : q / denom q a = q.gcd a := by
    refine Nat.eq_of_mul_eq_mul_right (den_pos hq a) ?_
    rw [Nat.div_mul_cancel (den_dvd ..),denom,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  rw [liftNum,hh,numer,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem of_lift (hd : d ∈ q.divisors) (hv : v ∈ units d) :
    liftNum q d v < q ∧ denom q (liftNum q d v) = d ∧ numer q (liftNum q d v) = v := by
  have hp := Nat.pos_of_mem_divisors hd
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hd
  obtain ⟨hv,hc⟩ := unit_iff.mp hv
  have ht := Nat.pos_of_ne_zero hq
  have hw := Nat.div_pos (Nat.le_of_dvd ht hd) hp
  have hg : q.gcd (liftNum q d v) = q/d := by
    unfold liftNum
    calc
      _ = ((q/d)*d).gcd ((q/d)*v) := by rw [Nat.div_mul_cancel hd]
      _ = _ := by rw [Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]
  rw [denom,numer,hg,liftNum,Nat.mul_div_cancel_left _ hw]
  exact ⟨(Nat.mul_lt_mul_of_pos_left hv hw).trans_eq (Nat.div_mul_cancel hd),
    Nat.eq_of_mul_eq_mul_left hw ((Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hd)).trans
      (Nat.div_mul_cancel hd).symm),rfl⟩

/-- Rational frequencies grouped by reduced denominator, including 0/1. -/
theorem sum_reduced (q : ℕ) (f : ℝ → M) :
    ∑ a ∈ range q, f ((a:ℝ)/q) =
    ∑ d ∈ q.divisors, ∑ v ∈ units d, f ((v:ℝ)/d) := by
  rw [sum_sigma' q.divisors units]
  refine sum_bij' (fun a _ => ⟨denom q a,numer q a⟩)
    (fun p _ => liftNum q p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hh := mem_range.mp ha
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨den_dvd ..,by omega⟩,num_unit hh⟩
  · intro p hp
    exact mem_range.mpr (of_lift (mem_sigma.mp hp).1 (mem_sigma.mp hp).2).1
  · intro a ha
    exact lift_num (lt_of_le_of_lt (by omega : 0 ≤ a) (mem_range.mp ha)) _
  · intro p hp
    have he := (of_lift (mem_sigma.mp hp).1 (mem_sigma.mp hp).2).2
    exact Sigma.ext he.1 (heq_of_eq he.2)
  · intro a ha
    exact congrArg f (num_frac (lt_of_le_of_lt (by omega : 0 ≤ a) (mem_range.mp ha)) a)

theorem sum_val (q : ℕ) [NeZero q] (f : ℕ → M) :
    ∑ u : ZMod q, f u.val = ∑ n ∈ range q, f n :=
  sum_bij' (fun u _ => u.val) (fun n _ => (n:ZMod q))
    (fun _ _ => mem_range.mpr (val_lt _)) (fun _ _ => mem_univ _)
    (fun _ _ => natCast_zmod_val _) (fun n hn => by rw [val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)])
    (fun _ _ => rfl)

theorem sum_val_units (q : ℕ) [NeZero q] (f : ℕ → M) :
    ∑ u : (ZMod q)ˣ, f u.val.val = ∑ n ∈ units q, f n :=
  sum_bij' (fun u _ => u.val.val) (fun n hn => unitOfCoprime n (unit_iff.mp hn).2)
    (fun u _ => unit_iff.mpr ⟨val_lt _,val_coe_unit_coprime u⟩) (fun _ _ => mem_univ _)
    (fun u _ => Units.ext (natCast_zmod_val _)) (fun n hn => by
      change (n:ZMod q).val = n; rw [val_natCast,Nat.mod_eq_of_lt (unit_iff.mp hn).1])
    (fun _ _ => rfl)
