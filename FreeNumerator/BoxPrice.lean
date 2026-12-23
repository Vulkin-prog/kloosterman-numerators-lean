module

public import FreeNumerator.BoxRange
import FreeNumerator.Accumulation

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


variable {γ y : ℝ} {w : Pattern j} {s : Slot j}

def normed (L : ℝ) (k : ℕ) (z : ℝ) (w : Pattern j) (s : Slot j) (n : ℕ) :=
  (((L^(4*k+1))⁻¹ : ℝ):ℂ) * (rest z w s n:ℂ)

theorem l2_normed (hl : Scale X L) (hn : 0 ≤ N) (hx : 2*N ≤ X) (hj : j < k)
    (z : ℝ) (w : Pattern j) (s : Slot j) :
    l2 (box N) (normed L k z w s) ≤ √N := by
  have hp := hl.pos
  unfold normed
  rw [l2_smul _ _ (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact coefficient_norm hl hn hx hj z w s

theorem normed_test (hl : 0 < L) (hq : 0 < q) (hc : c.Coprime q) (hi : Segment N I)
    (hj : Segment M J) (hy : 0 ≤ y) (z : ℝ) (w : Pattern j) (s : Slot j) (k : ℕ) :
    ‖product (fun n => (rest z w s n:ℂ)) I J y (fun m n => delta q c (m*n))‖ ≤
      L^(4*k+1) * balancedProductMax M N (normed L k z w s) q := by
  have hw : (Trial.mk c 0 I J).Ok M N q := ⟨hc,hi,hj⟩
  have he := at_product hq hw (normed L k z w s) hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ L^(4*k+1)),← Complex.norm_real,← norm_mul]
  apply le_of_eq; congr 1
  simp only [product,normed,mul_sum,Complex.ofReal_inv]
  apply sum_congr rfl
  intro n _
  refine sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

namespace Setup

variable (h : Setup x α θ γ η L) (p : Match x α M N)
include h p

theorem sum_price (hb : l2 (box N) β ≤ √N) :
    ∑ q ∈ upto (x^θ), balancedProductMax M N β q ≤ L^28*x^(1-γ) := by
  have hp := h.scale.pos
  have hN : 0 < N := by linarith [p.first]
  have hX : 1 < M*N := by linarith [h.base p]
  have hQ := h.qone
  have hu : ∑ q ∈ upto (x^θ), balancedProductMax M N β q ≤ L^27*(M*N)^(1-γ) := by
    rcases room_or_long (h.mone p) hN hX hQ h.save (h.shift_m p) (h.shift_q p) h.gamma with hd|hr
    · have hl := direct_cumulative hN.le (zero_le_one.trans hQ)
        (fun _ hq => ⟨envelope_nn ..,direct_product hq hN.le hb M⟩)
      have hd' := long_cost hX hN.le (zero_le_one.trans hQ) le_rfl hd
      exact ((Weights.cumulative_lower hQ _).trans hl).trans (hd'.trans
        (mul_le_mul_of_nonneg_right ((h.scale.factor (by norm_num : (6:ℝ) ≤ 1099511627776)).trans
          (h.scale.pow (by decide : 2 ≤ 27))) (by have := zero_lt_one.trans hX; positivity)))
    · have hxp := zero_lt_one.trans hX
      refine (hr.total_balanced (h.base p) (h.trim p) hb).2.trans_eq ?_
      rw [boundaryGain,← rpow_mul hxp.le,show 47/40*γ*(40/47)=γ by ring,
        rpow_sub hxp,rpow_one,mul_div_assoc]
  have hx := h.xp
  refine hu.trans ?_
  have hX' := zero_lt_one.trans hX
  have hh : (M*N)^(1-γ) ≤ 2*x^(1-γ) := by
    refine (rpow_le_rpow hX'.le p.high (by linarith [h.gtop])).trans ?_
    rw [Real.mul_rpow (by norm_num) hx.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num)
      (by linarith [h.gamma])) (by positivity)
  have he : 2 ≤ L := (by norm_num : (2:ℝ) ≤ 2^20).trans h.scale.large
  rw [show (28:ℕ) = 27+1 by decide,pow_succ L 27,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ x^(1-γ)))) (by positivity : 0 ≤ L^27)
