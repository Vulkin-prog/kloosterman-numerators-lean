module

public import FreeNumerator.Triangle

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


lemma cutoff_pos (hx : 0 < X) : 0 < cutoff X := by unfold cutoff; positivity
lemma cutoff_one (hx : 1 ≤ X) : 1 ≤ cutoff X := one_le_rpow hx (by norm_num)
lemma cutoff_rate (hx : 0 < X) :
    (cutoff X)^(-(1/2:ℝ)) = X^(-(1/32:ℝ)) := by
  rw [cutoff,← rpow_mul hx.le]; norm_num

theorem window_width (hx : 16 ≤ X) (hm : X^(37/76:ℝ) ≤ M) :
    2*(cutoff X)^2*√(cutoff X) < M := by
  have hp : 0 < X := by linarith
  have hh := log_le_log (by norm_num) hx
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow] at hh
  norm_num at hh
  refine lt_of_lt_of_le ?_ hm
  unfold cutoff
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_sqrt,log_rpow,log_pow,Nat.cast_ofNat]
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

def baseline (X M : ℝ) := M * X^(-(1/32:ℝ))

theorem debit_bound (hx : 1 ≤ X) (hm : 0 < M) (hq : 0 < Q)
    (hM : X^(37/76:ℝ) ≤ M) (hQ : Q/M ≤ X^(1/76:ℝ)) :
    debit M Q (cutoff X) ≤ 4 * baseline X M := by
  have hp := zero_lt_one.trans_le hx
  have hz := log_nonneg hx
  have ha := log_le_log (by positivity) hM
  have hb := log_le_log (by positivity) hQ
  rw [log_rpow hp] at ha
  rw [log_div hq.ne' hm.ne',log_rpow hp] at hb
  rw [debit,add_div,show 4*baseline X M = baseline X M + baseline X M +
    (baseline X M + baseline X M) by ring]
  unfold baseline cutoff
  apply add_le_add <;> apply add_le_add <;> take_logs <;> linarith

theorem Triangle.mmin (h : Triangle Q M N) : (M*N)^(37/76:ℝ) ≤ M := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  obtain ⟨eq',em,en,es,eb,ea⟩ := h.logs
  take_logs; linarith

theorem tri_of_min (hm : 1 ≤ M) (hn : 1 ≤ N) (hmq : M ≤ Q)
    (h0 : (M*N)^(37/76:ℝ) ≤ M) (hh : Q^69 ≤ M^54*N^16) : Triangle Q M N := by
  have hp := zero_lt_one.trans_le hm; have hn' := zero_lt_one.trans_le hn
  have he := log_le_log (by positivity) h0
  rw [log_rpow (by positivity),log_mul hp.ne' hn'.ne'] at he
  exact ⟨hm,hn,hmq,by take_logs; linarith,hh⟩

theorem Triangle.budget (h : Triangle Q M N) (hqx : Q ≤ X) :
    Budget X Q M N (2*M) (cutoff (M*N)) (6 * (M*triRate Q M N)) := by
  have hp := h.mp; have hn := h.np
  have hx : 1 ≤ M*N := h.m.trans (le_mul_of_one_le_right hp.le h.n)
  have hx' := mul_pos hp hn
  have he := mul_pos hp h.ep
  refine ⟨?_,?_,fun H hH => h.bands hqx hH (by positivity) le_rfl le_rfl⟩
  · have hh := debit_bound hx hp h.qp h.mmin h.small_ratio
    have hu := mul_le_mul_of_nonneg_left h.floor_rate hp.le
    unfold baseline at hh
    linarith
  · rw [freeRate,cutoff_rate hx']
    have hv := add_le_add (add_le_add h.free_first h.free_second) h.floor_rate
    linarith [mul_le_mul_of_nonneg_left hv hp.le]

theorem Triangle.frame (h : Triangle Q M N) (hx : 2 ≤ M*N)
    (hL : Scale (((M*N)^2)^80) L) :
    Frame ((M*N)^2) L Q M N (2*M) (cutoff (M*N)) := by
  have hm := h.mp; have hn := h.np
  have hv : 2*(M*N) ≤ (M*N)^2 := by rw [sq];gcongr
  exact ⟨hL,by nlinarith,h.m.trans h.mq,h.n,hm,by positivity,cutoff_pos (mul_pos hm hn),
    (by linarith [h.qx]),(by nlinarith [h.m])⟩

theorem tri_uniform (h : Triangle Q M N) (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L)
    (hf : ∀ q ∈ box Q, (z q).Ok M N q) (hb : l2 (box N) β ≤ √N) :
    rms Q (corrected M (cutoff (M*N)) β z) ≤ L^19*(M*N)*triRate Q M N := by
  have hm := h.mp; have hn := h.np
  have hv : Q ≤ (M*N)^2 := h.qx.trans (le_self_pow₀ (by linarith) (by decide))
  have hz : Family Q M N (2*M) z := ⟨hf,fun q hq =>
    (Nat.cast_le.mpr <| card_le_card (hf q hq).second.sub).trans (card_box hm.le)⟩
  have hl := hL.pos; have he := h.ep
  refine ((h.frame hx hL).rectangles hz (h.budget hv) β).trans ?_
  calc
    _ ≤ L^18*√N*√N*(L*(M*triRate Q M N)) := by
      have hh : 6 ≤ L := hL.extra (by norm_num)
      have := l2_nn (box N) β
      gcongr
    _ = _ := by rw [mul_assoc (L^18),mul_self_sqrt hn.le]; ring
