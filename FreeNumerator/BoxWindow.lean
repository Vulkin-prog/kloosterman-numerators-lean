module

public import FreeNumerator.PartialSummation
public import FreeNumerator.BoxPrice
public import FreeNumerator.BoxSums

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

def outer (x y N : ℝ) (q c : ℕ) (g : Fn) (m : ℕ) :=
  ∑ n ∈ box N, if m*n ∈ window x y then (g n:ℂ)*delta q c (m*n) else 0

theorem swap (x y M N : ℝ) (q c : ℕ) (b : Bool) (g : Fn) :
    localSum x y M N q c b g = ∑ m ∈ box M, (free b m:ℂ) * outer x y N q c g m := by
  rw [localSum,sum_comm]
  apply sum_congr rfl
  intro m _
  simp only [outer,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun n _ => by split <;> ring

def uptoSum (J : Finset ℕ) (y N : ℝ) (q c : ℕ) (g : Fn) :=
  product (fun n => (g n:ℂ)) (box N) J y (fun m n => delta q c (m*n))

theorem difference (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 2*x)
    (J : Finset ℕ) (N : ℝ) (q c : ℕ) (g : Fn) :
    ∑ m ∈ J, outer x y N q c g m = uptoSum J y N q c g - uptoSum J x N q c g := by
  simp only [outer,uptoSum,product,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  simp only [mem_window hx hu,Nat.cast_mul]
  by_cases h : (m:ℝ)*n ≤ x
  · simp [h,h.trans hy,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

def price (M N L : ℝ) (k : ℕ) (z : ℝ) (w : Pattern j) (s : Slot j) (q : ℕ) :=
  L^(4*k+1) * balancedProductMax M N (normed L k z w s) q

lemma price_nn (hl : 0 < L) (M N : ℝ) (k : ℕ) (z : ℝ) (w : Pattern j) (s : Slot j) (q : ℕ) :
    0 ≤ price M N L k z w s q := mul_nonneg (by positivity) (envelope_nn ..)

theorem tail_price (hl : 0 < L) (hq : 0 < q) (hc : c.Coprime q)
    (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 2*x)
    (M N z : ℝ) (k : ℕ) (w : Pattern j) (s : Slot j) (r : ℕ) :
    ‖∑ m ∈ tailBox M r, outer x y N q c (rest z w s) m‖ ≤ 2*price M N L k z w s q := by
  rw [difference hx hy hu,two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (normed_test hl hq hc (Segment.all N) (tail_segment M r) (hx.trans hy) z w s k)
    (normed_test hl hq hc (Segment.all N) (tail_segment M r) hx z w s k))

namespace Setup

variable (h : Setup x α θ γ η L) (p : Match x α M N)
include h p

theorem pointwise (hq : 0 < q) (hc : c.Coprime q) (hy : x ≤ y) (hu : y ≤ 2*x)
    (b : Bool) (z : ℝ) (k : ℕ) (w : Pattern j) (s : Slot j) :
    ‖localSum x y M N q c b (rest z w s)‖ ≤ L*(2*price M N L k z w s q) := by
  rw [swap]
  exact by_parts h.scale (zero_le_one.trans (h.mone p)) (h.bounds p).1
    (mul_nonneg (by norm_num) (price_nn h.scale.pos ..)) b _
    (tail_price h.scale.pos hq hc h.xp.le hy hu M N z k w s)

theorem priced (hj : j < k) (z : ℝ) (w : Pattern j) (s : Slot j) :
    ∑ q ∈ upto (x^θ), L*(2*price M N L k z w s q) ≤ L^(4*k+31)*x^(1-γ) := by
  have hp := h.scale.pos
  have hx := h.xp
  have hb := l2_normed h.scale (by linarith [p.first] : 0 ≤ N) (h.bounds p).2 hj z w s
  simp only [price,← mul_sum]
  have h2 : (2:ℝ) ≤ L := (by norm_num : (2:ℝ) ≤ 2^20).trans h.scale.large
  refine le_trans (b := L*(L*(L^(4*k+1)*(L^28*x^(1-γ))))) ?_ (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul h2
      (mul_le_mul_of_nonneg_left (h.sum_price p hb) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => envelope_nn ..)) hp.le) hp.le
  · rw [pow_add L (4*k) 31,pow_succ]; ring
