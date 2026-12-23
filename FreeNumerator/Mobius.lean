module

public import FreeNumerator.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ArithmeticFunction
open scoped Moebius
variable {u : ℕ}

theorem mu_bound (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  rcases moebius_eq_or d with h|h|h <;> simp [h]

theorem mu_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  simp_rw [← ArithmeticFunction.intCoe_apply, ← coe_zeta_mul_apply,coe_zeta_mul_coe_moebius,
    ArithmeticFunction.one_apply]

theorem mu_coprime (hu : 0 < u) (b : ℕ) :
    ∑ d ∈ u.divisors with d ∣ b, (μ d : ℂ) = if b.Coprime u then 1 else 0 := by
  have he : u.divisors.filter (· ∣ b) = (b.gcd u).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors, hu.ne', (Nat.gcd_pos_of_pos_right b hu).ne',
      ne_eq, not_false_eq_true,and_true,Nat.dvd_gcd_iff]
    exact and_comm
  rw [he,mu_divisors]

theorem sieve_identity (hu : 0 < u) (S : Finset ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ S with b.Coprime u, f b =
      ∑ d ∈ u.divisors, (μ d : ℂ) * ∑ b ∈ S with d ∣ b, f b := by
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := u.divisors)]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter,← sum_mul,mu_coprime hu]
  simp
