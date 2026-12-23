module

public import FreeNumerator.FreeRate

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


variable {γ : ℝ}

/-- The slack η transfers powers between x and a contributing product MN.
All elementary losses are controlled by the same L. -/
structure Setup (x α θ γ η L : ℝ) : Prop where
  large : 64 ≤ x
  slack : 4 ≤ x^η
  scale : Scale (x^320) L
  alpha : 0 ≤ α
  atop : α ≤ 1
  theta : 0 < θ
  ttop : θ+η ≤ 1
  eta : 0 < η
  gamma : 0 < γ
  gtop : γ ≤ 1
  save : γ ≤ rate (α-η) (θ+η)

structure Match (x α M N : ℝ) : Prop where
  long : x^α ≤ M
  first : 1/2 ≤ N
  low : x ≤ 4*(M*N)
  high : M*N ≤ 2*x

namespace Setup

variable (h : Setup x α θ γ η L)
include h

theorem xp : 0 < x := by linarith [h.large]
theorem xone : 1 ≤ x := by linarith [h.large]
theorem qone : 1 ≤ x^θ := one_le_rpow h.xone h.theta.le
theorem level : 8*x ≤ x^320 := by
  refine le_trans (b := x^2) ?_ (pow_le_pow_right₀ h.xone (by decide : 2 ≤ 320))
  nlinarith [h.large]

variable (p : Match x α M N)
include p

theorem mone : 1 ≤ M := (one_le_rpow h.xone h.alpha).trans p.long
theorem base : 16 ≤ M*N := by linarith [p.low,h.large]

theorem bounds : 2*M ≤ x^320 ∧ 2*N ≤ x^320 := by
  have hn := p.first
  have hm := h.mone p
  have hx := p.high
  constructor <;> nlinarith [h.level]

theorem trim : Scale (((M*N)^2)^80) L := by
  have hx := h.base p
  have hX : 1 ≤ M*N := by linarith
  apply h.scale.mono
  · rw [← pow_mul]
    exact (by linarith : 2 ≤ M*N).trans (le_self_pow₀ hX (by decide))
  · rw [← pow_mul,show (320:ℕ) = 2*(2*80) by decide,pow_mul x]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith [p.high,h.large]) _

theorem shift_m : α-η ≤ mu0 M N := by
  have hx := h.xp
  have hX : 1 < M*N := by linarith [h.base p]
  have hm := zero_lt_one.trans_le (h.mone p)
  rw [mu0,le_div_iff₀ (log_pos hX)]
  have he := log_le_log (zero_lt_one.trans hX) p.high
  rw [log_mul (by norm_num) hx.ne'] at he
  have hl := log_le_log (by positivity) p.long
  have hs := log_le_log (by norm_num : (0:ℝ) < 4) h.slack
  rw [log_rpow hx] at hl hs
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 4)
  by_cases hu : 0 ≤ α-η
  · linarith [mul_le_mul_of_nonneg_left he hu,
      mul_le_mul_of_nonneg_right (by linarith [h.eta,h.atop] : α-η ≤ 1)
        (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hu).le
    (log_nonneg hX.le)) (log_nonneg (h.mone p))

theorem shift_q : theta0 M N (x^θ) ≤ θ+η := by
  have hX : 1 < M*N := by linarith [h.base p]
  rw [theta0,div_le_iff₀ (log_pos hX),log_rpow h.xp]
  have he := log_le_log h.xp p.low
  rw [log_mul (by norm_num) (by linarith)] at he
  have hs := log_le_log (by norm_num : (0:ℝ) < 4) h.slack
  rw [log_rpow h.xp] at hs
  linarith [mul_le_mul_of_nonneg_left he (add_pos h.theta h.eta).le,
    mul_le_mul_of_nonneg_right h.ttop (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

