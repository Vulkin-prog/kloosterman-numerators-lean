module

public import FreeNumerator.Simultaneous
public import FreeNumerator.BoxWindow

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


variable {γ y : ℝ} {S : Selection} {w : Pattern j}

/-- The arithmetic signs and binomial coefficients are included before
the modulus-dependent maximum. -/
theorem sum_identity (S : Selection) (x y : ℝ) (k q c : ℕ) :
    (∑ j ∈ range k, (sign k j:ℂ) *
      ∑ w ∈ S j, discrepancy x y q c (piece (truncation x k) w)) =
       discrepancy x y q c (sequence x k S) := by
  simp only [discrepancy,sequence,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm (s := window x y)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := S j),mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul]; ring

namespace Setup

variable (h : Setup x α θ γ η L)
include h

theorem dyad_count : ((dyads (2*x)).card:ℝ) ≤ L^2 :=
  (Nat.cast_le.mpr card_image_le).trans (level_card h.scale
    (by linarith [h.xp]) (by linarith [h.level,h.xp]))

theorem one_dyad (hj : j < k) (hm : x^α ≤ M) (hn : N ∈ dyads (2*x))
    (b : Bool) (z : ℝ) (w : Pattern j) (s : Slot j) :
    Uniform x (x^θ) (L^(4*k+31)*x^(1-γ))
      (fun q c y => localSum x y M N q c b (rest z w s)) := by
  intro u hu
  by_cases hv : x ≤ 4*(M*N) ∧ M*N ≤ 2*x
  · have p : Match x α M N := ⟨hm,dyad_lower hn,hv.1,hv.2⟩
    refine le_trans ?_ (h.priced p hj z w s)
    exact sum_le_sum fun q hq => h.pointwise p (upto_pos hq) (hu q hq).1 (hu q hq).2.1
      (hu q hq).2.2 b z k w s
  have hp := h.scale.pos
  have hx := h.xp
  have hm' : 0 ≤ M := (by positivity : 0 ≤ x^α).trans hm
  have hn' : 0 ≤ N := by linarith [dyad_lower hn]
  simp only [empty_sum hx.le hm' hn' hv,norm_zero,sum_const_zero]
  positivity

theorem one_box (hj : j < k) (hw : long x α w) (z : ℝ) :
    Uniform x (x^θ) (L^(4*k+33)*x^(1-γ)) (test x (piece z w)) := by
  obtain ⟨s,b,hs,hm⟩ := hw
  have hp := h.scale.pos
  have hx := h.xp
  have hu := add_up (dyads (2*x))
    (fun N q c y => localSum x y (w s) N q c b (rest z w s))
    (fun _ hn => h.one_dyad hj hm hn b z w s) h.dyad_count (by positivity)
  rw [← mul_assoc,← pow_add,show 2+(4*k+31) = 4*k+33 by omega] at hu
  exact hu.congr fun q c y => (piece_discrepancy hx.le hs w z y q c).symm

theorem one_row (hs : Allowed x α k S) (hj : j ∈ range k) (z : ℝ) :
    Uniform x (x^θ) (L^(9*k+33)*x^(1-γ))
      (fun q c y => (sign k j:ℂ)*∑ w ∈ S j, discrepancy x y q c (piece z w)) := by
  have hp := h.scale.pos
  have hx := h.xp
  have hj' := mem_range.mp hj
  have hc := (Nat.cast_le.mpr (card_le_card (hs j hj).1)).trans
    (box_count h.scale hx.le (by linarith [h.level]) hj')
  have hh := add_up (S j) (fun w => test x (piece z w))
    (fun w hw => h.one_box hj' ((hs j hj).2 w hw) z) hc (by positivity)
  have he := hh.smul (by positivity) (sign_bound h.scale k j)
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,
    show k+4*k+(4*k+33) = 9*k+33 by omega] at he
  exact he

theorem total (hs : Allowed x α k S) :
    ∑ q ∈ upto (x^θ), maximum x (sequence x k S) q ≤ L^(10*k+33)*x^(1-γ) := by
  have hp := h.scale.pos
  have hx := h.xp
  have hk : ((range k).card:ℝ) ≤ L^k := by
    rw [card_range]
    refine le_trans (b := (2:ℝ)^k) (by exact_mod_cast k.lt_two_pow_self.le) ?_
    exact pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 2^20).trans h.scale.large) _
  have hw := add_up (range k)
    (fun j q c y => (sign k j:ℂ)*∑ w ∈ S j, discrepancy x y q c (piece (truncation x k) w))
    (fun _ hj => h.one_row hs hj _) hk (by positivity)
  rw [← mul_assoc,← pow_add,show k+(9*k+33) = 10*k+33 by omega] at hw
  have h' : Uniform x (x^θ) (L^(10*k+33)*x^(1-γ)) (test x (sequence x k S)) :=
    hw.congr fun q c y => sum_identity S x y k q c
  exact h'.maximum_le hx.le
