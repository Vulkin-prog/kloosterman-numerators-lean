module

public import FreeNumerator.ToBlock
public import FreeNumerator.Spectrum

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


def tailPrice (Q N H : ℝ) := Q * √((1+Q/N)/H)
def blockPrice (Q N P U H : ℝ) := Q * cap P Q H * H * blockRate Q N U H

/-- At each width we can choose any of the three estimates. -/
def affordable (X Q N P H V : ℝ) : Prop :=
  Q ≤ V ∨ tailPrice Q N H ≤ V ∨
    ∃ U, H ≤ U ∧ H ≤ 128*Q*U/N ∧ H ≤ √Q ∧ U ≤ X ∧ blockPrice Q N P U H ≤ V

structure Frame (X L Q M N P D : ℝ) : Prop where
  scale : Scale (X^80) L
  base : 2 ≤ X
  q : 1 ≤ Q
  n : 1 ≤ N
  m : 0 < M
  p : 0 < P
  d : 0 < D
  qx : 2*Q ≤ X
  nx : 2*N ≤ X

namespace Frame

variable (h : Frame X L Q M N P D)
include h
lemma low : Scale X L := h.scale.mono h.base (le_self_pow₀ (by linarith [h.base]) (by decide))
lemma qp : 0 < Q := zero_lt_one.trans_le h.q
lemma np : 0 < N := zero_lt_one.trans_le h.n
lemma free : 0 < freeRate Q N D := freeRate_pos h.qp h.np h.d

theorem scarce (hf : Family Q M N P z) (β : ℕ → ℂ) (A : ℕ → Finset ℕ)
    (hs : ∀ q ∈ box Q, A q ⊆ highSet D q) (hl : ∀ q ∈ box Q, ((A q).card:ℝ) ≤ L) :
    rms Q (fun q => portion β (z q) q (A q)) ≤
      L^13 * √N * l2 (box N) β * (P*freeRate Q N D) := by
  have hp := h.qp; have hn := h.np; have hh := h.scale.pos; have ht := h.p
  have he (q : ℕ) (hq : q ∈ box Q) :
      ‖portion β (z q) q (A q)‖ ≤ L*(P/Q)*‖(freeMax β N D q : ℂ)‖ := by
    have hu : 0 ≤ freeMax β N D q := Maximum.nonneg ..
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,mul_assoc]
    refine (norm_sum_le ..).trans ((sum_pos_bound (fun k hk => ?_)).trans
      (mul_le_mul_of_nonneg_right (hl q hq) (by positivity)))
    rw [norm_mul]
    exact mul_le_mul ((weight_card (pos_box hq) (hf.short q hq) ..).trans
      (div_le_div_of_nonneg_left ht.le hp ((mem_box hp.le).mp hq).1.le))
      (free_at (pos_box hq) (hf.ok q hq).cop (hs q hq hk) (hf.ok q hq).first β)
      (norm_nonneg _) (by positivity)
  refine (rms_point Q _ _ (by positivity) he).trans ?_
  have hb : l2 (box Q) (fun q => (freeMax β N D q : ℂ)) ≤
      L^12 * √(Q*N) * l2 (box N) β * freeRate Q N D := by
    simpa only [l2,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      free_bound h.scale h.base hp hn h.qx h.nx h.d β
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (sqrt_nonneg Q)) (by positivity)) ?_
  rw [sqrt_mul hp.le]
  apply le_of_eq; field_simp; ring_nf
  rw [sq_sqrt hp.le]; ring

theorem powered (hf : Family Q M N P z) (β : ℕ → ℂ) (r : ℕ × Bool)
    (hu : (width r:ℝ) ≤ U) (hr : (width r:ℝ) ≤ 128*Q*U/N)
    (hs : (width r:ℝ) ≤ √Q) (hux : U ≤ X) :
    rms Q (fun q => portion β (z q) q (many D (z q) q r)) ≤
      L^8 * √N * l2 (box N) β * blockPrice Q N P U (width r) := by
  have hp := h.qp; have hn := h.np; have hw := width_pos r
  have hc := cap_pos h.p h.qp (by positivity : 0 < (width r:ℝ))
  have he := block_l2 (I := fun s _ => (z s).I) h.scale h.base h.q h.n
    (width_one r) hu hr hs (by linarith [h.qx]) (by linarith [h.nx]) hux
      (Bands.valid hf h.p h.qp D r) β (fun s hs _ _ => (hf.ok s hs).first)
  simp_rw [translate_sum D z r β _ hc]
  rw [rms,l2_smul _ _ hc.le]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc.le)
    (sqrt_nonneg _)) ?_
  rw [sqrt_mul hp.le,blockPrice]
  apply le_of_eq; ring_nf
  rw [sq_sqrt hp.le]; ring
