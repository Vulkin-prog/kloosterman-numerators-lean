module

public import FreeNumerator.Inflation

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod Real RML.ExpSum.Weil

def common (q : ℕ) (a b : ℤ) := q.gcd (a.gcd b)

def bound (q : ℕ) (a b : ℤ) : ℝ :=
  (q.divisors.card : ℝ) * √(q:ℝ) * √(common q a b)

theorem common_pos {q : ℕ} (hq : 0 < q) (a b : ℤ) : 0 < common q a b :=
  Nat.gcd_pos_of_pos_left _ hq

theorem common_factor (p q : ℕ) (a b : ℤ) :
    common (p*q) (p*a) (p*b) = p * common q a b := by
  rw [common,Int.gcd_mul_left,Int.natAbs_natCast,Nat.gcd_mul_left]; rfl

theorem crude (q : ℕ) [NeZero q] (a b : ℤ) : ‖K q a b‖ ≤ q := by
  unfold K kloostermanUnitSum
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply,sum_const,card_univ,ZMod.card_units_eq_totient,
    nsmul_eq_mul,mul_one,Nat.cast_le]
  exact Nat.totient_le _

variable {p j : ℕ}

lemma prime_constant (hp : p.Prime) (j : ℕ) (a b : ℤ) :
    ((j:ℝ)+1) * √(p^j : ℕ) ≤ bound (p^j) a b := by
  have hh : (1:ℝ) ≤ common (p^j) a b := by exact_mod_cast common_pos (pow_pos hp.pos j) a b
  rw [bound,Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_add,Nat.cast_one]
  exact le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hh)

lemma pp_sharp (hp : p.Prime) [NeZero (p^(j+2))]
    (a b : ℤ) (ha : ¬(p : ℤ) ∣ a) :
    ‖K (p^(j+2)) a b‖ ≤ ((j+2:ℕ)+1:ℝ) * √(p^(j+2) : ℕ) := by
  by_cases h : p = 2 ∧ j < 3
  · obtain ⟨rfl,hj⟩ := h
    refine (crude _ _ _).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    interval_cases j <;> norm_num
  apply pp_unit hp a b ha (by positivity)
  by_cases he : p = 2
  · have hj : 3 ≤ (j:ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
    simp only [rootScale,he,ite_true,Nat.cast_ofNat,Nat.cast_add]
    nlinarith
  · simp only [rootScale,ite_eq_right he,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma prime_est (hp : p.Prime) [NeZero p] (a b : ℤ) : ‖K p a b‖ ≤ bound p a b := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0
  · have hh : 2 * √(p:ℝ) ≤ bound p a b := by simpa [one_add_one_eq_two] using prime_constant hp 1 a b
    exact (kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero prime_bound p _ _ h).trans hh
  push Not at h
  have h1 : p ∣ a.gcd b := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h.2)
  have hc : common p a b = p := Nat.gcd_eq_left h1
  have hh : (1:ℝ) ≤ p.divisors.card := by
    exact_mod_cast card_pos.mpr (show p.divisors.Nonempty from ⟨1,Nat.one_mem_divisors.mpr hp.ne_zero⟩)
  refine (crude _ _ _).trans ?_
  rw [bound,hc,mul_assoc,Real.mul_self_sqrt (by positivity)]
  exact le_mul_of_one_le_left (by positivity) hh

lemma bound_scale (hp : p.Prime) (q : ℕ) (hq : 0 < q) (a b : ℤ) :
    p * bound q a b ≤ bound (p*q) (p*a) (p*b) := by
  have hle : (q.divisors.card : ℝ) ≤ (p*q).divisors.card := by
    exact Nat.cast_le.mpr <| card_le_card <| Nat.divisors_subset_of_dvd
      (Nat.mul_pos hp.pos hq).ne' (dvd_mul_left ..)
  rw [bound,bound,common_factor,Nat.cast_mul,Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg p),Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ ≤ (p:ℝ) * (((p*q).divisors.card : ℝ) * √(q:ℝ) * √(common q a b)) := by gcongr
    _ = _ := by
      conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg p)]
      ring

theorem prime_power (hp : p.Prime) (n : ℕ) (hn : 0 < n) [NeZero p]
    (a b : ℤ) : ‖K (p^n) a b‖ ≤ bound (p^n) a b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using prime_est hp a b
    | succ n =>
      by_cases ha : (p : ℤ) ∣ a
      · by_cases hb : (p : ℤ) ∣ b
        · obtain ⟨a,rfl⟩ := ha
          obtain ⟨b,rfl⟩ := hb
          rw [inflate_prime (j := n+1) hp (by omega),norm_mul,Complex.norm_natCast]
          refine (mul_le_mul_of_nonneg_left (ih (by omega) a b) (Nat.cast_nonneg p)).trans ?_
          simpa only [pow_succ' p (n+1)] using bound_scale hp (p^(n+1)) (pow_pos hp.pos _) a b
        rw [flip]
        exact (pp_sharp (j := n) hp b a hb).trans (prime_constant hp (n+2) _ _)
      exact (pp_sharp (j := n) hp a b ha).trans (prime_constant hp (n+2) _ _)
