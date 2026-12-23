module

public import FreeNumerator.LiftRate

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real Lift

variable {X L Q N D : ℝ} {β : ℕ → ℂ}

theorem freeRate_pos (hq : 0 < Q) (hn : 0 < N) (hd : 0 < D) : 0 < freeRate Q N D := by
  unfold freeRate primary; positivity

theorem free_bound (hL : Scale (X^80) L) (hx : 2 ≤ X) (hq : 0 < Q) (hn : 0 < N)
    (hqx : 2*Q ≤ X) (hnx : 2*N ≤ X) (hd : 0 < D) (β : ℕ → ℂ) :
    √(∑ q ∈ box Q, freeMax β N D q ^ 2) ≤ L^12 * √(Q*N) * l2 (box N) β * freeRate Q N D := by
  have h := hL.mono hx (le_self_pow₀ (by linarith) (by decide))
  have hl := hL.pos; have hr := freeRate_pos hq hn hd; have hb := l2_nn (box N) β
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  let c := 8*L^18*Q*N*freeRate Q N D ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have he (g : ℕ) (hg : g ∈ upto (2*N)) :
      ∑ q ∈ box Q, ∑ W ∈ cover D (2*Q/g), piece β N W g q ≤
        L^2*(c * l2 (box (N/g)) (restrictSeq β g) ^ 2) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun _ hw =>
      by_dyad hL hx hq hn hqx hnx hd hg hw β)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cover_card h (by positivity)
      ((le_scale (upto_pos hg) hq).trans hqx)) (by positivity)
  refine (sum_le_sum fun _ hq' => descend h hq.le hqx hq' hn.le D β).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum he) hl.le).trans ?_
  rw [← mul_sum,← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total_energy h hn hnx β) hc) (sq_nonneg L)) hl.le) ?_
  have h8 : 8 ≤ L^2 := h.factor (by norm_num)
  calc
    _ = 8 * (L^22*(Q*N)*l2 (box N) β ^ 2*freeRate Q N D ^ 2) := by unfold c; ring
    _ ≤ L^2 * (L^22*(Q*N)*l2 (box N) β ^ 2*freeRate Q N D ^ 2) := by gcongr
    _ = _ := by ring

/-- Theorem 2.1. The proof also covers small or empty dyads and all positive cutoffs. -/
theorem thm_2_1 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Q N D : ℝ}, 1 ≤ Q → 1 ≤ N → 0 < D → ∀ β : ℕ → ℂ,
      √(∑ q ∈ box Q, freeMax β N D q ^ 2) ≤
        C*(2*Q*N)^ε * √(Q*N) * l2 (box N) β * freeRate Q N D := by
  obtain ⟨C,hC,h⟩ := Scale.stretch 80 12 (by decide) he
  refine ⟨C,hC,fun {Q N D} hq hn hd β => ?_⟩
  have hp := zero_lt_one.trans_le hq; have hp' := zero_lt_one.trans_le hn
  have hqx : 2*Q ≤ 2*Q*N := le_mul_of_one_le_right (by positivity) hn
  have hnx : 2*N ≤ 2*Q*N := by gcongr; linarith
  have hx : 2 ≤ 2*Q*N := by linarith
  obtain ⟨L,hL,he⟩ := h _ hx
  have hb := l2_nn (box N) β; have hr := freeRate_pos hp hp' hd
  refine (free_bound hL hx hp hp' hqx hnx hd β).trans ?_
  gcongr
