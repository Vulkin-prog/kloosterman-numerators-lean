module

public import FreeNumerator.Wide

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


def corrected (M D : ℝ) (β : ℕ → ℂ) (z : ℕ → Trial) (q : ℕ) :=
  rectangle β (z q).I (z q).J (residual M D (z q).ξ q (z q).c)

def mainWave (D : ℝ) (β : ℕ → ℂ) (z : ℕ → Trial) (q : ℕ) :=
  rectangle β (z q).I (z q).J (pureUpper D (z q).ξ q (z q).c)

structure Budget (X Q M N P D V : ℝ) : Prop where
  fixed : debit M Q D ≤ V
  rare : P * freeRate Q N D ≤ V
  bands : ∀ H : ℝ, 1 ≤ H → affordable X Q N P H V

namespace Frame

variable (h : Frame X L Q M N P D) (hf : Family Q M N P z)
include h hf

theorem upper_price (hb : Budget X Q M N P D V) (β : ℕ → ℂ) :
    rms Q (mainWave D β z) ≤ L^17 * √N * l2 (box N) β * V := by
  let c (q : ℕ) := portion β (z q) q (middle D (z q) q)
  let a (r : ℕ × Bool) (q : ℕ) := portion β (z q) q (few D (z q) q r)
  let b (r : ℕ × Bool) (q : ℕ) := portion β (z q) q (many D (z q) q r)
  let B := L^13 * √N * l2 (box N) β * V
  have hl := h.scale.pos; have hβ := l2_nn (box N) β
  have hv := (debit_pos h.m h.qp h.d).trans_le hb.fixed
  have hn : 0 ≤ B := by unfold B; positivity
  have hs (A : ℕ → Finset ℕ) (hu : ∀ q ∈ box Q, A q ⊆ highSet D q)
      (ht : ∀ q ∈ box Q, ((A q).card:ℝ) ≤ L) :
      rms Q (fun q => portion β (z q) q (A q)) ≤ B :=
    (h.scarce hf β A hu ht).trans (mul_le_mul_of_nonneg_left hb.rare (by positivity))
  have hc : rms Q c ≤ B := hs (fun q => middle D (z q) q) (fun _ _ => filter_subset ..)
    (fun q _ => le_trans (by exact_mod_cast central_card (q := q) (S := highSet D q) (filter_subset ..) (z q).ξ) h.scale.one)
  have he (r : ℕ × Bool) (_ : r ∈ labels X) :
      rms Q (fun q => a r q + b r q) ≤ B+B := by
    refine (rms_add ..).trans (add_le_add (hs (fun q => few D (z q) q r) ?_ ?_)
      (h.reg_price hf β r (hb.bands _ (width_one r))))
    · exact fun _ _ _ hk => (mem_filter.mp (mem_filter.mp hk).1).1
    · exact fun q hq => (Nat.cast_le.mpr <| sparse_card (pos_box hq) (filter_subset ..) ..).trans
        (h.low.divisors ((le_box h.qp.le hq).trans h.qx))
  have heq : rms Q (mainWave D β z) =
      rms Q (fun q => c q + ∑ r ∈ labels X, (a r q + b r q)) :=
    rms_congr fun q hq => partition_high (pos_box hq) ((le_box h.qp.le hq).trans h.qx) ..
  rw [heq]
  refine (rms_add ..).trans (le_trans (add_le_add hc ((rms_sum Q (labels X)
    (fun r q => a r q + b r q)).trans ((sum_pos_bound he).trans
      (mul_le_mul_of_nonneg_right (labels_card h.low) (by positivity))))) ?_)
  have h3 : 3 ≤ L := h.low.extra (by norm_num)
  calc
    B+L^3*(B+B) ≤ L^3*B+L^3*(B+B) := add_le_add_left (le_mul_of_one_le_left hn (one_le_pow₀ h.low.one)) _
    _ = 3*L^3*B := by ring
    _ ≤ L*L^3*B := by gcongr
    _ = _ := by unfold B; ring

theorem error_price (β : ℕ → ℂ) :
    rms Q (fun q => corrected M D β z q - mainWave D β z q) ≤
      L^6 * √N * l2 (box N) β * debit M Q D := by
  have hp := h.qp; have hn := h.np; have hd := debit_pos h.m h.qp h.d
  have hb := l2_nn (box N) β; have hl := h.scale.pos
  refine (rms_const hp.le (B := √(2*N)*l2 (box N) β * (L^5*debit M Q D/Q))
    (by positivity) ?_).trans ?_
  · intro q hq
    unfold corrected mainWave rectangle
    rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    have he : ∑ n ∈ (z q).I, ‖β n‖ ≤ √(2*N)*l2 (box N) β :=
      (sum_le_sum_of_subset_of_nonneg (hf.ok q hq).first.sub (by intros; positivity)).trans
        ((l2_l1 _ _).trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (card_box hn.le)) hb))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (row_error h.low hp h.qx hq (hf.ok q hq).cop
      (hf.ok q hq).second h.m h.d _ _) (norm_nonneg _)
  · have hh : 2*√2 ≤ L := h.low.extra (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = 2*√2*L^5*√N*l2 (box N) β*debit M Q D := by field_simp
      _ ≤ L*L^5*√N*l2 (box N) β*debit M Q D := by gcongr
      _ = _ := by ring

/-- All estimates of §9, uniform in the four local choices. -/
theorem rectangles (hb : Budget X Q M N P D V) (β : ℕ → ℂ) :
    rms Q (corrected M D β z) ≤ L^18 * √N * l2 (box N) β * V := by
  have hl := h.scale.pos; have hβ := l2_nn (box N) β
  have hd := debit_pos h.m h.qp h.d
  have hv := hd.trans_le hb.fixed
  have hh := rms_add Q (fun q => corrected M D β z q - mainWave D β z q) (mainWave D β z)
  simp only [sub_add_cancel] at hh
  refine hh.trans ((add_le_add (h.error_price hf β) (h.upper_price hf hb β)).trans ?_)
  calc
    _ ≤ L^17*√N*l2 (box N) β*V+L^17*√N*l2 (box N) β*V := by
      have := hb.fixed; gcongr; exact h.low.one; decide
    _ = 2*(L^17*√N*l2 (box N) β*V) := by ring
    _ ≤ L*(L^17*√N*l2 (box N) β*V) :=
      mul_le_mul_of_nonneg_right (h.low.extra (by norm_num)) (by positivity)
    _ = _ := by ring
