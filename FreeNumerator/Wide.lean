module

public import FreeNumerator.BandPrices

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


lemma regular_size (w : Trial) (D : ℝ) (q : ℕ) (r : ℕ × Bool) :
    (many D w q r).card ≤ width r :=
  (card_filter_le ..).trans (strip_card (filter_subset ..) ..)

theorem weight_square (hq : 0 < q) (hw : w.Ok M N q) (r : ℕ × Bool) (D : ℝ) :
    l2 (many D w q r) (waveWeight q w.ξ w.J) ^ 2 ≤ (width r:ℝ)⁻¹ := by
  have hp := width_pos r
  rw [l2_sq]
  refine (sum_pos_bound (fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (strip_weight hq hw.second (many_in_strip hk)) 2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| regular_size ..) (sq_nonneg _)).trans ?_
  rw [sq,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem wide_one (hq : 0 < q) (hx : (q:ℝ) ≤ 2*Q) (hp : 0 < Q) (hn : 0 < N)
    (hw : w.Ok M N q) (β : ℕ → ℂ) (D : ℝ) (r : ℕ × Bool) :
    ‖portion β w q (many D w q r)‖ ≤
      2 * √N * l2 (box N) β * √((1+Q/N)/(width r:ℝ)) := by
  have hb := l2_nn (box N) β; have hH := width_pos r
  apply le_of_sq_le_sq _ (by positivity)
  have he : l2 (many D w q r) (fun k => Ksum β q ((w.c:ℤ)*k) w.I) ^ 2 ≤
      (q+2*N)*l2 (box N) β ^ 2 := by
    rw [l2_sq]
    exact (sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_range.mpr (many_le hk))
      (fun _ _ _ => sq_nonneg _)).trans (k_spectrum hq hw.cop hn.le hw.first.sub β)
  refine (pow_le_pow_left₀ (norm_nonneg _) (l2_dot ..) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul (weight_square hq hw r D) he (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hn.le,sq_sqrt (by positivity)]
  have he' : (q:ℝ)+2*N ≤ 4*(N+Q) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
    (by positivity)) ?_
  apply le_of_eq; field_simp; ring

theorem crude_one (hq : 0 < q) (hn : 0 < N) (hw : w.Ok M N q)
    (β : ℕ → ℂ) (D : ℝ) (r : ℕ × Bool) :
    ‖portion β w q (many D w q r)‖ ≤ 2 * √N * l2 (box N) β := by
  have hb := l2_nn (box N) β; have hH := width_pos r
  refine (norm_sum_le ..).trans <| le_trans (sum_pos_bound (X :=
    (width r:ℝ)⁻¹ * (√(2*N)*l2 (box N) β)) ?_) ?_
  · intro k hk
    rw [norm_mul]
    exact mul_le_mul (strip_weight hq hw.second (many_in_strip hk))
      (Ksum_crude _ _ _ hw.first.sub hn.le) (norm_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (regular_size ..))
      (by positivity)).trans ?_
    rw [mul_inv_cancel_left₀ (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    gcongr; norm_num

theorem Frame.reg_price (h : Frame X L Q M N P D) (hf : Family Q M N P z)
    (β : ℕ → ℂ) (r : ℕ × Bool) (ha : affordable X Q N P (width r) V) :
    rms Q (fun q => portion β (z q) q (many D (z q) q r)) ≤
      L^13 * √N * l2 (box N) β * V := by
  have hp := h.qp; have hn := h.np; have hb := l2_nn (box N) β
  have hl := h.scale.pos; have hH := width_pos r
  have h4 : 4 ≤ L^13 := (h.scale.extra (by norm_num)).trans (le_self_pow₀ h.scale.one (by decide))
  rcases ha with ha | ha | ⟨U,hu,hr,hs,hx,hv⟩
  · have hh (q : ℕ) (hq : q ∈ box Q) := crude_one (pos_box hq) hn (hf.ok q hq) β D r
    refine (rms_const hp.le (by positivity) hh).trans ?_
    calc
      _ = 4 * √N * l2 (box N) β * Q := by ring
      _ ≤ _ := by gcongr
  · have hh (q : ℕ) (hq : q ∈ box Q) := wide_one (pos_box hq) (le_box hp.le hq) hp hn
      (hf.ok q hq) β D r
    refine (rms_const hp.le (by positivity) hh).trans ?_
    have ht : 0 ≤ tailPrice Q N (width r) := by unfold tailPrice; positivity
    calc
      _ = 4 * √N * l2 (box N) β * tailPrice Q N (width r) := by unfold tailPrice; ring
      _ ≤ _ := by gcongr
  · have hU := lt_of_lt_of_le (by positivity) hu
    have hc := cap_pos h.p h.qp (by positivity : 0 < (width r:ℝ))
    have ht := rate_nn hp hn hU (by positivity : 0 < (width r:ℝ))
    have hp' : 0 ≤ blockPrice Q N P U (width r) := by unfold blockPrice; positivity
    refine (h.powered hf β r hu hr hs hx).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.scale.pow (by decide)) (sqrt_nonneg _)) hb)
      hv hp' (by positivity)
