module

public import FreeNumerator.Amplify

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
def gain₁ (Q N U : ℝ) := √((1+N/Q)/U)
def gain₂ (Q N U H : ℝ) := (Q/(N*U*H^3))^(1/8:ℝ)
def gain₃ (Q N U H : ℝ) := √(Q*U/N) * Q^(-(1/16:ℝ)) * H^(-(1/8:ℝ))
def blockRate (Q N U H : ℝ) := gain₁ Q N U + gain₂ Q N U H + gain₃ Q N U H

variable {Q N U H X Y : ℝ}

theorem one_gain (Q N U : ℝ) : 0 ≤ gain₁ Q N U := sqrt_nonneg _
theorem two_gain (hq : 0 ≤ Q) (hn : 0 ≤ N) (hu : 0 ≤ U) (hh : 0 ≤ H) :
    0 ≤ gain₂ Q N U H := by unfold gain₂; positivity
theorem three_gain (hq : 0 < Q) (_hn : 0 ≤ N) (_hu : 0 ≤ U) (hh : 0 < H) :
    0 ≤ gain₃ Q N U H := by unfold gain₃; positivity
theorem rate_nn (hq : 0 < Q) (hn : 0 < N) (hu : 0 < U) (hh : 0 < H) :
    0 ≤ blockRate Q N U H :=
  add_nonneg (add_nonneg (one_gain ..) (two_gain hq.le hn.le hu.le hh.le))
    (three_gain hq hn.le hu.le hh)

theorem gain₂_pow (hq : 0 < Q) (hn : 0 < N) (hu : 0 < U) (hh : 0 < H) :
    (gain₂ Q N U H)^8 = Q/(N*U*H^3) := by
  rw [gain₂,← rpow_mul_natCast (by positivity)]
  norm_num

theorem gain₃_pow (hq : 0 < Q) (hn : 0 < N) (hu : 0 < U) (hh : 0 < H) :
    (gain₃ Q N U H)^8 = (Q*U/N)^4 / √Q / H := by
  rw [gain₃,mul_pow,mul_pow,← rpow_mul_natCast hq.le,← rpow_mul_natCast hh.le,
    show (8:ℕ) = 2*4 by rfl,pow_mul,sq_sqrt (by positivity)]
  norm_num
  rw [rpow_neg hq.le,rpow_neg_one,← sqrt_eq_rpow]
  ring

lemma fourth_add (hx : 0 ≤ X) (hy : 0 ≤ Y) : X^4+Y^4 ≤ (X+Y)^4 := by
  calc
    _ ≤ (X^2+Y^2)^2 := by nlinarith [mul_nonneg (sq_nonneg X) (sq_nonneg Y)]
    _ ≤ ((X+Y)^2)^2 := by gcongr; nlinarith
    _ = _ := by ring

theorem main7_gain (hq : 0 < Q) (hn : 0 < N) (hu : 0 < U) (hh : 0 < H) :
    √(√(main7 Q U H (128*Q*U/N))) ≤
      128*Q*U*H^2 * ((gain₂ Q N U H)^2 + (gain₃ Q N U H)^2) := by
  have hm : 0 ≤ main7 Q U H (128*Q*U/N) := by unfold main7; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  have he (z : ℝ) (hz : 0 ≤ z) : √(√z)^4 = z := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hz]
  rw [he _ hm,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_add (sq_nonneg _) (sq_nonneg _))
    (by positivity))
  rw [← pow_mul,← pow_mul,show (2:ℕ)*4=8 by rfl,gain₂_pow hq hn hu hh,gain₃_pow hq hn hu hh]
  unfold main7
  rw [mul_add,mul_add]
  apply add_le_add
  · field_simp
    norm_num
  · field_simp; norm_num

theorem budget_gain (hq : 0 < Q) (hn : 0 < N) (hu : 0 < U) (hh : 0 < H) :
    Amp.budget Q N U H (128*Q*U/N) ≤ 128*(Q*U*H)^2 * blockRate Q N U H ^ 2 := by
  have h1 := one_gain Q N U; have h2 := two_gain hq.le hn.le hu.le hh.le
  have h3 := three_gain hq hn.le hu.le hh
  have he : N*Q*U*H^2 + Q^2*U*H^2 = (Q*U*H)^2 * gain₁ Q N U ^ 2 := by
    rw [gain₁,sq_sqrt (by positivity)]; field_simp; ring
  unfold Amp.budget
  rw [he]
  refine le_trans (add_le_add (show (Q*U*H)^2 * gain₁ Q N U ^ 2 ≤
      128*(Q*U*H)^2 * gain₁ Q N U ^ 2 by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left (main7_gain hq hn hu hh) (by positivity))) ?_
  rw [← mul_assoc (Q*U),show Q*U*(128*Q*U*H^2) = 128*(Q*U*H)^2 by ring,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold blockRate; nlinarith [mul_nonneg h1 h2,mul_nonneg h2 h3,mul_nonneg h1 h3]
