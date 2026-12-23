module

public import FreeNumerator.Room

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


lemma shortPrice_pos (hm : 0 < M) (hr : 0 < R) (hk : 0 < K) : 0 < shortPrice M R K :=
  by unfold shortPrice; positivity

theorem affordable_full (hq : 0 < Q) (hh : 1 ≤ H) (hp : Q ≤ P)
    (h : affordable X Q N (2*Q) H V) : affordable X Q N (2*P) H V := by
  have he (A : ℝ) (ha : Q ≤ A) : cap (2*A) Q H = H⁻¹ := by
    refine min_eq_right ((inv_le_one_of_one_le₀ hh).trans ?_)
    rw [one_le_div hq]; linarith
  unfold affordable blockPrice at h ⊢
  rw [he P hp]
  rw [he Q le_rfl] at h
  exact h

namespace Room

variable (h : Room M N Q R)
include h

theorem budget (hK : 1 ≤ K) (hKR : K ≤ R) (hqx : Q ≤ X) :
    Budget X Q M N (2*(M/K)) (cutoff (M*N)) (6*shortPrice M R K) := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  have hk := zero_lt_one.trans_le hK; have ht := shortPrice_pos hm hr hk
  refine ⟨?_,?_,?_⟩
  · have := debit_bound h.xone hm hq h.mmin h.ratio
    linarith [h.base_price hK hKR]
  · refine (mul_le_mul_of_nonneg_left h.free (by positivity)).trans ?_
    have he : K⁻¹ ≤ K^(-(13/40:ℝ)) := by take_logs;linarith [log_nonneg hK]
    calc
      _ = 6*(M/R*K⁻¹) := by field_simp; norm_num
      _ ≤ _ := by unfold shortPrice; gcongr
  intro H hh
  rcases le_total (M/K) Q with hl|hl
  · obtain ⟨ha,hb⟩ := h.upper_price hK hKR hl
    exact ha.bands hqx hh (by positivity) le_rfl (by linarith)
  rcases le_total (N^(37/39:ℝ)) Q with ht'|ht'
  · obtain ⟨ha,hb⟩ := h.lower_price hK hKR hl ht'
    exact affordable_full hq hh hl (ha.bands hqx hh (by positivity) le_rfl (by linarith))
  · exact Or.inl (by linarith [h.very_small hK hKR ht'])

theorem frame (hK : 1 ≤ K) (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L) :
    Frame ((M*N)^2) L Q M N (2*(M/K)) (cutoff (M*N)) := by
  have hm := h.mp; have hn := h.np; have hk := zero_lt_one.trans_le hK
  have hv : 2*(M*N) ≤ (M*N)^2 := by rw [sq];gcongr
  exact ⟨hL,by nlinarith,h.q,h.n,hm,by positivity,cutoff_pos (mul_pos hm hn),
    (by linarith [h.qx]),(by nlinarith [h.m])⟩

/-- Uniform short rectangles. A length M/K can contain up to M/K+1 integers. -/
theorem shorter (hK : 1 ≤ K) (hKR : K ≤ R) (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L)
    (hf : Family Q M N (2*(M/K)) z) (β : ℕ → ℂ) :
    rms Q (corrected M (cutoff (M*N)) β z) ≤ L^19 * √N * l2 (box N) β * shortPrice M R K := by
  have hp := h.mp; have hn := h.np; have hl := hL.pos; have hb := l2_nn (box N) β
  have hv := h.qx.trans (le_self_pow₀ h.xone (by decide : (2:ℕ) ≠ 0))
  have hs := shortPrice_pos hp h.rp (zero_lt_one.trans_le hK)
  refine ((h.frame hK hx hL).rectangles hf (h.budget hK hKR hv) β).trans ?_
  calc
    _ ≤ L^18*√N*l2 (box N) β*(L*shortPrice M R K) := by
      have hh : 6 ≤ L := hL.extra (by norm_num)
      gcongr
    _ = _ := by ring

theorem rectangles (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L)
    (hf : ∀ q ∈ box Q, (z q).Ok M N q) (hb : l2 (box N) β ≤ √N) :
    rms Q (corrected M (cutoff (M*N)) β z) ≤ L^19 * (M*N)/R := by
  have hp := h.mp; have hn := h.np; have hl := hL.pos; have hr := h.rp
  have hz : Family Q M N (2*(M/1)) z := by
    rw [div_one]
    exact ⟨hf,fun q hq =>
      (Nat.cast_le.mpr <| card_le_card (hf q hq).second.sub).trans (card_box hp.le)⟩
  refine (h.shorter le_rfl h.r hx hL hz β).trans ?_
  rw [shortPrice,one_rpow,mul_one]
  calc
    _ ≤ L^19*√N*√N*(M/R) := by gcongr
    _ = _ := by rw [mul_assoc (L^19),mul_self_sqrt hn.le]; ring
