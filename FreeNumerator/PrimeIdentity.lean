module

public import FreeNumerator.Dyads
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


/-- Multiplication of arithmetic functions below is Dirichlet convolution. -/
abbrev Fn := ArithmeticFunction ℝ
abbrev ones : Fn := ArithmeticFunction.zeta
abbrev lambda : Fn := ArithmeticFunction.vonMangoldt
abbrev logWeight : Fn := ArithmeticFunction.log

def muSmall (z : ℝ) : Fn := ⟨fun n => if (n:ℝ) ≤ z then ArithmeticFunction.moebius n else 0,
  by simp⟩

def truncation (x : ℝ) (k : ℕ) := (2*x)^((k:ℝ)⁻¹)

theorem truncated_inverse (hn : (n:ℝ) ≤ z) :
    (1 - muSmall z * ones) n = 0 := by
  have he : (muSmall z * ones) n = ((ArithmeticFunction.moebius : Fn)*ones) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.coe_mul_zeta_apply]
    apply sum_congr rfl
    intro d hd
    have hh := (Nat.cast_le.mpr (Nat.divisor_le hd)).trans hn
    simp [muSmall,hh]
  rw [sub_apply,he,ArithmeticFunction.coe_moebius_mul_coe_zeta,sub_self]

theorem strict_power {f : Fn} (hz : 0 ≤ z)
    (hf : ∀ n : ℕ, (n:ℝ) ≤ z → f n = 0) (hk : 0 < k)
    (hn : (n:ℝ) ≤ z^k) : (f^k) n = 0 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => simpa only [pow_one] using hf n (by simpa only [pow_one] using hn)
  | succ k hk ih =>
    rw [pow_succ,ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro p hp
    by_cases h : (p.2:ℝ) ≤ z
    · rw [hf _ h,mul_zero]
    have h' : (p.1:ℝ) ≤ z^k := by
      by_contra! h'
      have hh := not_le.mp h
      have hl : z^k * z < (p.1:ℝ)*p.2 :=
        (mul_le_mul_of_nonneg_right h'.le hz).trans_lt
          (mul_lt_mul_of_pos_left hh ((pow_nonneg hz k).trans_lt h'))
      rw [← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hp).1,← pow_succ] at hl
      exact hn.not_gt hl
    rw [ih h',zero_mul]

theorem omitted (hk : 0 < k) (hx : 0 ≤ x) (hn : (n:ℝ) ≤ 2*x) :
    ((1-muSmall (truncation x k) * ones)^k * lambda) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have hz : 0 ≤ truncation x k := by unfold truncation; positivity
  have hn' := (Nat.cast_le.mpr (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp))).trans hn
  have he : (p.1:ℝ) ≤ truncation x k^k := by
    rwa [truncation,rpow_inv_natCast_pow (by positivity) hk.ne']
  rw [strict_power hz (fun _ h => truncated_inverse h) hk he,zero_mul]

/-- Row j corresponds to j+1 truncated Möbius factors, j copies
of the constant-one function, and one logarithm. -/
def row (z : ℝ) (j : ℕ) := muSmall z^(j+1) * ones^j * logWeight
def sign (k j : ℕ) := (-1:ℝ)^j * (k.choose (j+1):ℝ)

theorem expand (z : ℝ) (k : ℕ) :
    (1-muSmall z * ones)^k * lambda =
      lambda - ∑ j ∈ range k, sign k j • row z j := by
  rw [sub_eq_neg_add,add_pow,sum_range_succ']
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,add_mul,one_mul,sum_mul]
  rw [sub_eq_neg_add,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h : (muSmall z * ones)^(j+1) * lambda = row z j := by
    rw [mul_pow,pow_succ ones,row,show logWeight = ones * lambda from
      ArithmeticFunction.zeta_mul_vonMangoldt.symm]
    ring
  have hs : sign k j • row z j = algebraMap ℝ Fn (sign k j) * row z j :=
    Algebra.smul_def (sign k j) (row z j)
  rw [hs,sign,map_mul,map_pow,map_neg,map_one,map_natCast,← h]
  erw [neg_pow (muSmall z * ones) (j+1),pow_succ (-1:Fn)]
  ring

/-- Heath-Brown's identity with the actual von Mangoldt function
throughout the full initial interval. -/
theorem identity (hk : 0 < k) (hx : 0 ≤ x) (hn : (n:ℝ) ≤ 2*x) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ range k, sign k j * row (truncation x k) j n := by
  have hu := omitted hk hx hn
  rw [expand,sub_apply,_root_.sum_apply,sub_eq_zero] at hu
  exact hu
