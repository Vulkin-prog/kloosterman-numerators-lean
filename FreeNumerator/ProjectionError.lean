module

public import FreeNumerator.Offsets

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


open Bands

lemma Scale.extra {a : ℝ} (h : Scale X L) (ha : a ≤ 1048576) : a ≤ L :=
  ha.trans (by have := h.large; norm_num at this; exact this)

theorem weight_mass (hL : Scale X L) (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hj : Segment M J) (hp : 0 ≤ P) (hJ : (J.card:ℝ) ≤ P) (ξ : ℝ)
    {S : Finset ℕ} (hs : S ⊆ range q) :
    ∑ k ∈ S, ‖waveWeight q ξ J k‖ ≤ P/q + L^3 := by
  rw [split_bands hq hx ξ]
  refine add_le_add ((sum_pos_bound (fun k _ => weight_card hq hJ ξ k)).trans
    (mul_le_of_le_one_left (by positivity) (by exact_mod_cast central_card hs ξ))) ?_
  refine (sum_pos_bound (X := 1) ?_).trans (by rw [mul_one]; exact labels_card hL)
  intro r _
  refine (sum_pos_bound (fun k hk => strip_weight hq hj hk)).trans ?_
  have hw := width_pos r
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast strip_card hs ξ r

theorem mean_error (hL : Scale X L) (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hj : Segment M J) (hm : 0 < M) (hD : 0 < D) (ξ : ℝ) (n : ℕ) :
    ‖meanError D ξ q J n‖ ≤ (2*M/q+L^3)*(L/D) := by
  have hl := hL.pos
  have hb : (J.card:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr <| card_le_card hj.sub).trans (card_box hm.le)
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weight_mass hL hq hx hj (by positivity) hb ξ (filter_subset (fun k => D < (denom q k:ℝ)) _))
    (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split
  · have hd := den_pos hq k
    have hh := hL.divisors ((Nat.cast_le.mpr (Nat.le_of_dvd hq (den_dvd q k))).trans hx)
    have ht := Nat.totient_pos.mpr hd
    refine (norm_average hd).trans ?_
    rw [le_div_iff₀ hD,mul_comm,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (mem_filter.mp hk).2.le (by positivity)).trans
      ((phi_ratio hd).trans hh)
  · rw [norm_zero]; positivity

def debit (M Q D : ℝ) := M/√D + D^2 + (M+Q)/D

lemma debit_pos (hm : 0 < M) (hp : 0 < Q) (hD : 0 < D) : 0 < debit M Q D := by
  unfold debit; positivity

theorem row_error (hL : Scale X L) (hp : 0 < Q) (hx : 2*Q ≤ X)
    (hq : q ∈ box Q) (hc : c.Coprime q) (hj : Segment M J) (hm : 0 < M)
    (hD : 0 < D) (ξ : ℝ) (n : ℕ) :
    ‖(∑ m ∈ J, residual M D ξ q c m n) - ∑ m ∈ J, pureUpper D ξ q c m n‖ ≤
      L^5 * debit M Q D / Q := by
  have h := pos_box hq; have he := (le_box hp.le hq).trans hx
  have hh := ((mem_box hp.le).mp hq).1.le
  have hl := hL.pos
  rw [expansion h hc]
  refine (norm_sub_le ..).trans ((add_le_add (small_error hL h he hj hm hD ξ c n)
    (mean_error hL h he hj hm hD ξ n)).trans ?_)
  conv_rhs => rw [debit,mul_add,add_div]
  refine add_le_add ?_ ?_
  · calc
      _ = (2*L)*((M/√D+D^2)/q) := by ring
      _ ≤ L^5*((M/√D+D^2)/Q) := by
        have h1 : 2*L ≤ L^5 := (mul_le_mul_of_nonneg_right (hL.extra (by norm_num : (2:ℝ) ≤ _))
          hl.le).trans (by rw [← sq]; exact hL.pow (by decide))
        gcongr
      _ = _ := by ring
  · have ht : 2 ≤ L^3 := (hL.extra (by norm_num)).trans (le_self_pow₀ hL.one (by decide))
    calc
      _ ≤ (L^3*M/Q+L^3)*(L/D) := by gcongr
      _ = L^4*((M+Q)/D)/Q := by field_simp
      _ ≤ _ := by gcongr; exact hL.one; decide
