module

public import FreeNumerator.PrimePowers
public import Mathlib.Data.Nat.Factorization.Induction

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod Real RML.ExpSum.Weil

variable {m n q a : ℕ}

theorem bound_twist (a b c : ℤ) (hc : IsUnit (c : ZMod q)) :
    bound q (c*a) (c*b) = bound q a b := by
  rw [bound,bound,common,common,Int.gcd_mul_left,
    ((int_unit q c).mp hc).gcd_mul_left_cancel_right]

theorem bound_mul (h : m.Coprime n) (a b : ℤ) :
    bound (m*n) a b = bound m a b * bound n a b := by
  have he : common (m*n) a b = common m a b * common n a b := by
    unfold common
    rw [Nat.gcd_comm, h.gcd_mul, Nat.gcd_comm (a.gcd b), Nat.gcd_comm (a.gcd b)]
  rw [bound,bound,bound,h.card_divisors_mul,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem crt [NeZero m] [NeZero n] [NeZero (m*n)] (h : m.Coprime n) (a b : ℤ) :
    K (m*n) a b =
    K m (crtLeftCoeff m n * a) (crtLeftCoeff m n * b) *
    K n (crtRightCoeff m n * a) (crtRightCoeff m n * b) := by
  rw [K,K,K,kloostermanUnitSum_crt h]
  simp only [map_intCast,Prod.fst_intCast,Prod.snd_intCast,Int.cast_mul]

theorem K_one (a b : ℤ) : ‖K 1 a b‖ ≤ bound 1 a b := by
  refine (crude _ _ _).trans ?_
  simp [bound,common]

/-- Weil–Estermann estimate with the single divisor factor. All prime powers,
both zero coefficients and the modulus one are included. -/
theorem estermann (q : ℕ) : ∀ [NeZero q], ∀ a b : ℤ, ‖K q a b‖ ≤ bound q a b := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => intro h; exact (NeZero.ne 0 rfl).elim
  | prime_pow p n hp =>
    by_cases hn : n = 0
    · subst n
      simp only [pow_zero]
      exact fun a b => K_one a b
    let : NeZero p := ⟨hp.ne_zero⟩
    intro a b
    exact prime_power hp _ (Nat.pos_of_ne_zero hn) a b
  | coprime m n hm hn h ih jh =>
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    intro _ a b
    rw [crt h,norm_mul,bound_mul h,← bound_twist a b _ (crtLeftCoeff_isUnit h),
      ← bound_twist a b _ (crtRightCoeff_isUnit h)]
    exact mul_le_mul (ih _ _) (jh _ _) (norm_nonneg _) ((norm_nonneg _).trans (ih _ _))

theorem common_le (hq : 0 < q) (a b : ℤ) : common q a b ≤ ng q a := by
  refine Nat.le_of_dvd (ng_pos hq a) (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ?_)
  exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)

theorem with_gcd (q : ℕ) [NeZero q] (a b : ℤ) :
    ‖K q a b‖ ≤ (q.divisors.card : ℝ) * √(q:ℝ) * √(ng q a) := by
  refine (estermann q a b).trans ?_
  unfold bound
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr
    (common_le (NeZero.pos _) a b))) (by positivity)

theorem unit_estimate (q : ℕ) [NeZero q] (a b : ℤ) (ha : IsUnit (a : ZMod q)) :
    ‖K q a b‖ ≤ (q.divisors.card : ℝ) * √(q:ℝ) := by
  have hg : ng q a = 1 := ((int_unit q a).mp ha).symm.gcd_eq_one
  simpa only [hg,Nat.cast_one,Real.sqrt_one,mul_one] using with_gcd q a b
