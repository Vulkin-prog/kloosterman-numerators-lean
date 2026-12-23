module

public import FreeNumerator.Rectangle

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}


def triRate (Q M N : ℝ) := (Q^69/(M^54*N^16))^(1/80:ℝ)
def triU (Q M N : ℝ) := Q^(1/10:ℝ)*(Q/N)^(-(3/5:ℝ))*(Q/M)^(-(2/5:ℝ))
def cutoff (X : ℝ) := X^(1/16:ℝ)

structure Triangle (Q M N : ℝ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  mq : M ≤ Q
  ratio : N^(37/39:ℝ) ≤ M
  bound : Q^69 ≤ M^54 * N^16

theorem sqrt_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x+√y :=
  (sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_sqrt hx,sq_sqrt hy,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

namespace Triangle

variable (h : Triangle Q M N)
include h

lemma qp : 0 < Q := zero_lt_one.trans_le (h.m.trans h.mq)
lemma mp : 0 < M := zero_lt_one.trans_le h.m
lemma np : 0 < N := zero_lt_one.trans_le h.n
lemma up : 0 < triU Q M N := by
  have := h.qp; have := h.mp; have := h.np; unfold triU; positivity
lemma ep : 0 < triRate Q M N := by
  have := h.qp; have := h.mp; have := h.np; unfold triRate; positivity

theorem logs :
    0 ≤ log Q ∧ 0 ≤ log M ∧ 0 ≤ log N ∧ log M ≤ log Q ∧
    37*log N ≤ 39*log M ∧ 69*log Q ≤ 54*log M+16*log N := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  have ha := log_le_log (by positivity) h.ratio
  have hb := log_le_log (by positivity) h.bound
  rw [log_rpow hn] at ha
  simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat] at hb
  exact ⟨log_nonneg (h.m.trans h.mq),log_nonneg h.m,log_nonneg h.n,log_le_log hm h.mq,
    by linarith,hb⟩

theorem amp_le : triU Q M N ≤ Q := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  unfold triU; take_logs; linarith

theorem free_first : primary Q N ≤ triRate Q M N := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  unfold primary triRate; take_logs; linarith

theorem free_second : N^(-(1/34:ℝ)) ≤ triRate Q M N := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  unfold triRate; take_logs; linarith

theorem qx : Q ≤ M*N := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  take_logs; linarith

theorem small_ratio : Q/M ≤ (M*N)^(1/76:ℝ) := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  take_logs; linarith

theorem floor_rate : (M*N)^(-(1/32:ℝ)) ≤ triRate Q M N := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  unfold triRate; take_logs; linarith

theorem tail (hh : 0 < H) (hwide : triU Q M N ≤ H ∨ Q*triU Q M N/N ≤ H ∨ √Q ≤ H) :
    tailPrice Q N H ≤ 2*(M * triRate Q M N) := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  have hu := h.up; have he := h.ep
  have h0 : Q*√(1/H) ≤ M * triRate Q M N ∧ Q*√((Q/N)/H) ≤ M * triRate Q M N := by
    rcases hwide with hh'|hh'|hh'
    all_goals
      have h' := log_le_log (by positivity) hh'
      simp (disch := positivity) only [triU,log_sqrt,log_mul,log_rpow,log_div] at h'
      unfold triRate
      constructor <;> take_logs <;> linarith
  rw [tailPrice,add_div,two_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (sqrt_subadd (by positivity) (by positivity)) hq.le) ?_
  rw [mul_add]; exact add_le_add h0.1 h0.2

theorem first : Q * gain₁ Q N (triU Q M N) ≤ 2*(M*triRate Q M N) := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  have hu := h.up
  rw [gain₁,add_div,two_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (sqrt_subadd (by positivity) (by positivity)) hq.le) ?_
  rw [mul_add]; unfold triU triRate
  apply add_le_add <;> take_logs <;> linarith

theorem block (hh : 0 < H) (_hP : 0 < P) (hPM : P ≤ 2*M) :
    blockPrice Q N P (triU Q M N) H ≤ 6*(M*triRate Q M N) := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  have hu := h.up; have he := h.ep
  have hc : Q*cap P Q H*H ≤ Q := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_right (P/Q) H⁻¹) hq.le) hh.le) ?_
    rw [mul_assoc,inv_mul_cancel₀ hh.ne',mul_one]
  have hc' : Q*cap P Q H*H ≤ 2*M*H := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_left (P/Q) H⁻¹) hq.le) hh.le) ?_
    rw [mul_div_cancel₀ _ hq.ne']
    gcongr
  have ht := (mul_le_mul_of_nonneg_right hc (one_gain Q N (triU Q M N))).trans h.first
  have hh' : Q*cap P Q H*H*gain₂ Q N (triU Q M N) H ≤ 2*(M*triRate Q M N) ∧
      Q*cap P Q H*H*gain₃ Q N (triU Q M N) H ≤ 2*(M*triRate Q M N) := by
    have h2 := two_gain hq.le hn.le hu.le hh.le
    have h3 := three_gain hq hn.le hu.le hh
    rcases le_total H (Q/M) with hl|hl
    · have h' := log_le_log hh hl
      rw [log_div hq.ne' hm.ne'] at h'
      refine ⟨(mul_le_mul_of_nonneg_right hc' h2).trans ?_,
        (mul_le_mul_of_nonneg_right hc' h3).trans ?_⟩
      · unfold gain₂ triU triRate; take_logs; linarith
      · unfold gain₃ triU triRate; take_logs; linarith
    · have h' := log_le_log (by positivity) hl
      rw [log_div hq.ne' hm.ne'] at h'
      refine ⟨(mul_le_mul_of_nonneg_right hc h2).trans ?_,
        (mul_le_mul_of_nonneg_right hc h3).trans ?_⟩
      · unfold gain₂ triU triRate; take_logs; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
      · unfold gain₃ triU triRate; take_logs; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold blockPrice blockRate
  linarith [hh'.1,hh'.2]

theorem bands (hqx : Q ≤ X) (hh : 1 ≤ H) (hP : 0 < P) (hPM : P ≤ 2*M)
    (hv : 6*(M*triRate Q M N) ≤ V) : affordable X Q N P H V := by
  have hp := zero_lt_one.trans_le hh
  have hu := h.up; have hq := h.qp; have hn := h.np
  by_cases ht : triU Q M N ≤ H ∨ Q*triU Q M N/N ≤ H ∨ √Q ≤ H
  · have := mul_pos h.mp h.ep
    exact Or.inr <| Or.inl ((h.tail hp ht).trans (by linarith))
  push Not at ht
  have hr : H ≤ 128*Q*triU Q M N/N := by
    refine ht.2.1.le.trans ?_
    gcongr; linarith
  exact Or.inr <| Or.inr ⟨_,ht.1.le,hr,ht.2.2.le,h.amp_le.trans hqx,
    (h.block hp hP hPM).trans hv⟩
