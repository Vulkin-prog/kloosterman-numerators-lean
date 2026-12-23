module

public import FreeNumerator.Rates

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real

/-- Linearize a positive monomial inequality. -/
macro "take_logs" : tactic =>
  `(tactic| (
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_sqrt,Real.log_rpow,
      Real.log_pow,Real.log_inv,Real.log_one,Nat.cast_ofNat]))

def primary (Q N : ℝ) := Q^(-(1/80:ℝ))*(Q/N)^(1/5:ℝ)
def unitRate (Q N : ℝ) := primary Q N + Q^(-(1/32:ℝ))
def freeRate (Q N D : ℝ) := primary Q N + N^(-(1/34:ℝ)) + D^(-(1/2:ℝ))
def firstU (Q N : ℝ) := Q^(1/10:ℝ)*(Q/N)^(-(3/5:ℝ))
def otherU (Q N : ℝ) := Q^(1/16:ℝ)/(Q/N)
def singleU (Q N : ℝ) := max (firstU Q N) (otherU Q N)

variable {Q N U X : ℝ}

theorem primary_pos (hq : 0 < Q) (hn : 0 < N) : 0 < primary Q N := by unfold primary; positivity
theorem unitRate_pos (hq : 0 < Q) (hn : 0 < N) : 0 < unitRate Q N := by
  unfold unitRate primary; positivity

theorem single_one (hq : 0 < Q) (hn : 0 < N) (ht : Q/N ≤ Q^(1/16:ℝ)) :
    1 ≤ singleU Q N :=
  le_max_of_le_right <| (one_le_div (by positivity : 0 < Q/N)).mpr ht

theorem single_span (hq : 1 ≤ Q) (hn : 0 < N) :
    1 ≤ 128*Q*singleU Q N/N := by
  have hp := zero_lt_one.trans_le hq
  have hlo : otherU Q N ≤ singleU Q N := le_max_right ..
  calc
    _ ≤ Q^(1/16:ℝ) := one_le_rpow hq (by norm_num)
    _ = 1*Q*otherU Q N/N := by unfold otherU; field_simp
    _ ≤ _ := by
      have hh : 0 < otherU Q N := by unfold otherU; positivity
      gcongr; norm_num

theorem single_upper (hq : 1 ≤ Q) (hn : 1 ≤ N) (hqx : Q ≤ X) (hnx : N ≤ X) :
    singleU Q N ≤ X := by
  have hp := zero_lt_one.trans_le hq; have hy := zero_lt_one.trans_le hn
  have hx := hp.trans_le hqx
  have a := log_nonneg hq; have b := log_nonneg hn
  have e := log_le_log hp hqx; have f := log_le_log hy hnx
  unfold singleU firstU otherU
  apply max_le <;> take_logs <;> linarith

theorem gain1_single (hq : 1 ≤ Q) (hn : 1 ≤ N) (hT : Q/N ≤ Q^(1/16:ℝ)) :
    gain₁ Q N (singleU Q N) ≤ 2*unitRate Q N := by
  have hp := zero_lt_one.trans_le hq; have hy := zero_lt_one.trans_le hn
  have a := log_nonneg hq; have b := log_nonneg hn
  have h1 : 0 < firstU Q N := by unfold firstU; positivity
  have h2 : 0 < otherU Q N := by unfold otherU; positivity
  have h3 := h1.trans_le (show firstU Q N ≤ singleU Q N from le_max_left ..)
  have ht := unitRate_pos hp hy
  have hb (x : ℝ) (hx : 0 ≤ x) (h : 1+N/Q ≤ 2*x)
      (hx' : √(x / singleU Q N) ≤ unitRate Q N) :
      gain₁ Q N (singleU Q N) ≤ 2*unitRate Q N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx' (by norm_num))
    apply le_of_sq_le_sq _ (by positivity)
    rw [gain₁,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h3.le
  rcases le_total N Q with h|h
  · apply hb 1 zero_le_one (by linarith [(div_le_one hp).mpr h])
    refine le_trans (sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_one h1
      (le_max_left ..))) (le_add_of_le_of_nonneg ?_ (by positivity))
    have hc := log_le_log (by positivity) hT
    rw [log_div hp.ne' hy.ne',log_rpow hp] at hc
    unfold firstU primary
    take_logs; linarith
  · apply hb (N/Q) (by positivity) (by linarith [(one_le_div hp).mpr h])
    refine le_trans (sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) h2
      (le_max_right ..))) (le_add_of_nonneg_of_le (primary_pos hp hy).le ?_)
    unfold otherU
    take_logs; linarith


theorem gain2_single (hq : 0 < Q) (hn : 0 < N) :
    gain₂ Q N (singleU Q N) 1 ≤ unitRate Q N := by
  have h1 : 0 < firstU Q N := by unfold firstU; positivity
  have h2 : firstU Q N ≤ singleU Q N := le_max_left ..
  have he := log_le_log h1 h2
  have hp := h1.trans_le h2
  rw [firstU,log_mul (by positivity) (by positivity),log_rpow hq,log_rpow (by positivity),
    log_div hq.ne' hn.ne'] at he
  refine le_add_of_le_of_nonneg ?_ (by positivity : 0 ≤ Q^(-(1/32:ℝ)))
  unfold gain₂ primary
  take_logs; linarith

theorem gain3_single (hq : 0 < Q) (hn : 0 < N) :
    gain₃ Q N (singleU Q N) 1 ≤ unitRate Q N := by
  unfold unitRate singleU gain₃
  rcases le_total (firstU Q N) (otherU Q N) with h|h
  · rw [max_eq_right h]
    refine le_add_of_nonneg_of_le (primary_pos hq hn).le ?_
    unfold otherU
    take_logs; linarith
  · rw [max_eq_left h]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold firstU primary
    take_logs; linarith

theorem rate_single (hq : 1 ≤ Q) (hn : 1 ≤ N) (ht : Q/N ≤ Q^(1/16:ℝ)) :
    blockRate Q N (singleU Q N) 1 ≤ 4 * unitRate Q N := by
  have hp := zero_lt_one.trans_le hq; have hy := zero_lt_one.trans_le hn
  unfold blockRate
  linarith [gain1_single hq hn ht,gain2_single hp hy,gain3_single hp hy]

theorem trivial_unit (hq : 0 < Q) (hn : 0 < N)
    (ht : ¬(1 ≤ Q ∧ 1 ≤ N ∧ Q/N ≤ Q^(1/16:ℝ))) :
    1 ≤ unitRate Q N := by
  by_cases he : 1 ≤ Q
  · have hh := log_nonneg he
    have hc : Q^(1/16:ℝ) ≤ Q/N := by
      by_cases h : 1 ≤ N
      · exact le_of_not_ge (fun h' => ht ⟨he,h,h'⟩)
      · have := log_nonpos hn.le (not_le.mp h).le
        take_logs; linarith
    have hd := log_le_log (by positivity) hc
    rw [log_rpow hq,log_div hq.ne' hn.ne'] at hd
    refine le_add_of_le_of_nonneg ?_ (by positivity : 0 ≤ Q^(-(1/32:ℝ)))
    unfold primary; take_logs; linarith
  · refine le_add_of_nonneg_of_le (primary_pos hq hn).le ?_
    have := log_nonpos hq.le (not_le.mp he).le
    take_logs; linarith

