module

public import FreeNumerator.DirectEstimate

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


/-- The extension following Theorem 1.2. The upper endpoint for the
length exponent is absent. Both estimates retain the quadratic term. -/
theorem untwisted (he : 0 < ε) (hd : δ < 15/94*ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ : ℝ},
      1 ≤ M → 1 ≤ N → 1 ≤ Q₀ → 16 ≤ M*N → 37/76+ε ≤ mu0 M N →
      Q₀ ≤ (M*N)^(endpoint (mu0 M N)-ε) → ∀ β : ℕ → ℂ, l2 (box N) β ≤ √N →
      cumulative Q₀ (balancedMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (balancedProductMax M N β) ≤ C*(M*N)^(1-δ) := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (2*80) 27 (by decide) (sub_pos.mpr hd)
  refine ⟨max C 6,le_max_of_le_left hC,?_⟩
  intro M N Q₀ hm hn h0 hx hlo hq β hb
  have hp : 1 < M*N := by linarith
  have hv := zero_lt_one.trans hp
  rcases le_total (mu0 M N) (16/31) with hu|hu
  · have hr : Distribution M N Q₀ ε := ⟨hm,hn,h0,hx,hlo,hu,hq⟩
    have ht := hr.room he.le
    obtain ⟨L,hL,hb'⟩ := h _ (by linarith : 2 ≤ M*N)
    rw [pow_mul] at hL
    have hs : 15/94*ε ≤ 40/47 * omega0 M N Q₀ := by linarith [hr.saved he.le]
    have hh := (rate_to_power ht.xone hC hb' hs).trans (mul_le_mul_of_nonneg_right
      (le_max_left C 6) (by positivity))
    exact ⟨(ht.total_moving hx hL hb (fun _ => envelope_nn ..)
      (fun _ hp => ht.balanced_le hx hp β)).trans hh,
      (ht.total_moving hx hL hb (fun _ => envelope_nn ..)
      (fun _ hp => ht.balanced_product_le hx hp β)).trans hh⟩
  have hp' := zero_lt_one.trans_le hm
  have hn' := zero_le_one.trans hn
  have ht := zero_le_one.trans h0
  have hh := (long_cost hp hn' ht (by linarith : δ ≤ ε) (long_level hp hp' hu hq)).trans
    (mul_le_mul_of_nonneg_right (le_max_right C 6) (by positivity))
  exact ⟨(direct_cumulative hn' ht (fun _ hp => ⟨envelope_nn ..,direct_plain hp hp'.le hn' hb⟩)).trans hh,
    (direct_cumulative hn' ht (fun _ hp => ⟨envelope_nn ..,direct_product hp hn' hb M⟩)).trans hh⟩

