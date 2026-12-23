module

public import FreeNumerator.UnitSieve

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {X L Q N D : ℝ} {β : ℕ → ℂ} {I : ℕ → Finset ℕ} {c : ℕ → ℕ}

theorem free_pos (hq : 0 < Q) (hn : 0 < N) (hd : 0 < D) : 0 < freeRate Q N D := by
  unfold freeRate primary; positivity

theorem rate_large (hq : 0 < Q) (hn : 0 < N) (he : N^(16/17:ℝ) ≤ Q) :
    unitRate Q N ≤ freeRate Q N Q := by
  unfold unitRate freeRate
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hh := log_le_log (by positivity) he
  rw [log_rpow hn] at hh
  gcongr; take_logs; linarith

theorem rate_small (hq : 0 < Q) (hn : 0 < N) (he : Q ≤ N^(16/17:ℝ)) :
    √(N+Q^2) ≤ √(Q*N) * freeRate Q N Q := by
  have hh := log_le_log hq he
  rw [log_rpow hn] at hh
  have hm := primary_pos hq hn
  unfold freeRate
  rw [mul_add,mul_add]
  have hu : √(N+Q^2) ≤ Q + √N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    nlinarith [sqrt_nonneg N,sq_sqrt hn.le]
  refine hu.trans (add_le_add (le_add_of_nonneg_of_le (by positivity) ?_) ?_)
  · take_logs; linarith
  · take_logs; linarith

theorem Scale.twice {k : ℕ} (h : Scale (X^k) L) (hx : 2 ≤ X) (hk : 2 ≤ k) :
    Scale (2*X) L := by
  have he : 1 ≤ X := by linarith
  exact h.mono (by linarith)
    ((by nlinarith : 2*X ≤ X^2).trans (pow_le_pow_right₀ he hk))

/-- The two bounds for unit numerators meet at Q = N^(16/17). -/
theorem unit_both (hL : Scale (X^80) L) (hx : 2 ≤ X)
    (hq : 0 < Q) (hn : 1 ≤ 2*N) (hqx : Q ≤ X) (hnx : N ≤ X)
    (hc : ∀ q ∈ box Q, (c q).Coprime q) (hi : ∀ q ∈ box Q, Segment N (I q))
    (β : ℕ → ℂ) :
    l2 (box Q) (chosenK β c I) ≤ L^9 * √(Q*N) * l2 (box N) β * freeRate Q N Q := by
  have hn' : 0 < N := by linarith
  have hl := hL.pos; have hb := l2_nn (box N) β
  rcases le_total (N^(16/17:ℝ)) Q with h|h
  · exact (unit_block hL hx hq hn' hqx hnx hc hi β).trans
      (mul_le_mul_of_nonneg_left (rate_large hq hn' h) (by positivity))
  · have hs := Additive.unit_sieve (hL.twice hx (by decide)) hq hn (by gcongr) (by gcongr) hc hi β
    exact hs.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (hL.pow (by decide : 6 ≤ 9)) (rate_small hq hn' h) (by positivity)
        (by positivity)) hb).trans (by apply le_of_eq; ring))

