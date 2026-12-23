module

public import FreeNumerator.Maxima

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


theorem absorb_dyads (hL : Scale X L) (hq : 1 ≤ Q) (hx : Q ≤ X) :
    4*log Q + 5 ≤ L^2 := by
  have hh := (log_le_log (zero_lt_one.trans_le hq) hx).trans hL.log
  have hv : 10 ≤ L := hL.extra (by norm_num)
  nlinarith

theorem cumulative_scale (hL : Scale X L) (h0 : 1 ≤ Q₀) (hx : Q₀ ≤ X)
    {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) (h1 : f 1 = 0)
    (hb : 0 ≤ B) (h : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → measureQ Q f ≤ B) :
    cumulative Q₀ f ≤ L^2 * B :=
  (cumulative_bound h0 hf h1 hb h).trans (mul_le_mul_of_nonneg_right
    (absorb_dyads hL h0 hx) hb)

namespace Room

variable (hr : Room M N Q₀ R) (hx : 16 ≤ M*N)
  (hL : Scale (((M*N)^2)^80) L) (hb : l2 (box N) β ≤ √N)
include hr hx hL hb

theorem total_moving {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q)
    (hc : ∀ q, 0 < q → f q ≤ movingMax M N β q) :
    cumulative Q₀ f ≤ L^27 * (M*N)/boundaryGain R := by
  have he : f 1 = 0 := le_antisymm ((hc 1 one_pos).trans_eq (moving_one ..)) (hf _)
  have ht := (hr.frame le_rfl (by linarith) hL)
  have hp := hr.xp; have hl := hL.pos; have hg := boundary_pos hr.rp
  refine (cumulative_scale ht.low hr.q (by linarith [ht.qx,hr.qp]) hf he
    (B := L^25 * (M*N)/boundaryGain R) (by positivity) ?_).trans (le_of_eq (by ring))
  intro Q hQ hu
  have hv := hr.mono hQ hu
  exact (measureQ_mono hv.qp.le (fun q _ => hf q) (fun q hq => hc q (pos_box hq))).trans
    (hv.moving_max hx hL hb)

theorem total_plain :
    cumulative Q₀ (twistedMax M N β) ≤ L^21 * (M*N)/R := by
  have ht := (hr.frame le_rfl (by linarith) hL)
  have hp := hr.xp; have hl := hL.pos; have hg := hr.rp
  exact (cumulative_scale ht.low hr.q (by linarith [ht.qx,hr.qp]) (f := twistedMax M N β) (fun _ => envelope_nn ..) (twisted_one ..)
    (B := L^19*(M*N)/R) (by positivity) (fun _ hQ hu => (hr.mono hQ hu).plain_max hx hL hb)).trans_eq (by ring)

theorem total_product :
    cumulative Q₀ (productMax M N β) ≤ L^27 * (M*N)/boundaryGain R :=
  hr.total_moving hx hL hb (fun _ => envelope_nn ..) (fun _ hq => hr.product_le hx hq β)

theorem total_any :
    cumulative Q₀ (movingMax M N β) ≤ L^27 * (M*N)/boundaryGain R :=
  hr.total_moving hx hL hb (fun _ => envelope_nn ..) (fun _ _ => le_rfl)

theorem total_balanced :
    ∑ q ∈ upto Q₀, balancedMax M N β q ≤ L^27 * (M*N)/boundaryGain R ∧
    ∑ q ∈ upto Q₀, balancedProductMax M N β q ≤ L^27 * (M*N)/boundaryGain R := by
  have he : ∑ q ∈ upto Q₀, movingMax M N β q ≤ L^27 * (M*N)/boundaryGain R :=
    (cumulative_first hr.q _ (fun _ hQ hu => (hr.mono hQ hu).moving_max hx hL hb)).trans
      (hr.total_any hx hL hb)
  exact ⟨(sum_le_sum fun _ hq => hr.balanced_le hx (upto_pos hq) β).trans he,
    (sum_le_sum fun _ hq => hr.balanced_product_le hx (upto_pos hq) β).trans he⟩

end Room

lemma rate_to_power {C : ℝ} (hx : 1 ≤ X) (hC : 1 ≤ C) (hL : L^27 ≤ C*X^(η-δ))
    (hω : η ≤ 40/47*ω) :
    L^27 * X/boundaryGain (X^ω) ≤ C*X^(1-δ) := by
  have hp := zero_lt_one.trans_le hx; have hc := zero_lt_one.trans_le hC
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL hp.le)
    (boundary_pos (by positivity)).le) ?_
  unfold boundaryGain; take_logs
  linarith [mul_le_mul_of_nonneg_right hω (log_nonneg hx)]

/-- Theorem 1.2(ii). In addition to the product cutoff, the last estimate permits
a different monotone boundary at each modulus. Each positive δ below 15ε/94 works. -/
theorem thm_1_2_ii (he : 0 < ε) (hd : δ < 15/94*ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ : ℝ}, Distribution M N Q₀ ε → ∀ β : ℕ → ℂ,
      l2 (box N) β ≤ √N →
      cumulative Q₀ (twistedMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (productMax M N β) ≤ C*(M*N)^(1-δ) ∧
      cumulative Q₀ (movingMax M N β) ≤ C*(M*N)^(1-δ) := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (2*80) 27 (by decide) (sub_pos.mpr hd)
  refine ⟨C,hC,fun {M N Q₀} hr β hβ => ?_⟩
  have ht := hr.room he.le
  obtain ⟨L,hL,hb⟩ := h _ (by linarith [hr.x] : 2 ≤ M*N)
  rw [pow_mul] at hL
  have hs : 15/94*ε ≤ 40/47 * omega0 M N Q₀ := by linarith [hr.saved he.le]
  have hv := rate_to_power ht.xone hC hb hs
  refine ⟨(ht.total_plain hr.x hL hβ).trans (le_trans ?_ hv),
    (ht.total_product hr.x hL hβ).trans hv,(ht.total_any hr.x hL hβ).trans hv⟩
  have hp := ht.xp;have hl := hL.pos; have hg := boundary_pos ht.rp
  have hh := (boundary_range ht.r).2
  gcongr; exact hL.one; decide
