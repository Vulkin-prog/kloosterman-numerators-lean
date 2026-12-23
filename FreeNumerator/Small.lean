module

public import FreeNumerator.Expansion

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


theorem phi_ratio (hd : 0 < d) : (d:ℝ)/d.totient ≤ d.divisors.card := by
  have hp := Nat.totient_pos.mpr hd
  rw [div_le_iff₀ (by positivity)]
  have he : d ≤ d.divisors.card * d.totient := by
    calc
      d = ∑ n ∈ d.divisors, n.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _n ∈ d.divisors, d.totient := sum_le_sum fun _ hn =>
        Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = _ := by simp
  exact_mod_cast he

lemma norm_average (hd : 0 < d) : ‖average d‖ ≤ (d.totient:ℝ)⁻¹ := by
  rw [average,norm_div,Complex.norm_natCast,div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (mu_bound _)

lemma average_le_one (hd : 0 < d) : ‖average d‖ ≤ 1 :=
  (norm_average hd).trans <| inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hd)

lemma center_two (hq : 0 < q) (c k n : ℕ) : ‖centered q c k n‖ ≤ 2 := by
  unfold centered
  refine (norm_sub_le ..).trans ?_
  split
  · linarith [average_le_one (den_pos hq k),recPhase_norm q ((c:ZMod q)*k) n]
  · rw [norm_zero]; linarith [recPhase_norm q ((c:ZMod q)*k) n]

theorem wave_away (hq : 0 < q) (hj : Segment M J) (h : 0 < W)
    (ht : 1 ≤ 2 * W * circ (ξ-(k:ℝ)/q)) :
    ‖waveWeight q ξ J k‖ ≤ W/q := by
  rw [le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg (waveWeight q ξ J k))
    (Nat.cast_nonneg (α := ℝ) q))
  have he := mul_le_mul_of_nonneg_left (weight_distance hq hj ξ k) h.le
  linarith

namespace Minor

def fiber (M D ξ : ℝ) (q d : ℕ) := (smallSet M D ξ q).filter fun k => denom q k = d

lemma info (hk : k ∈ fiber M D ξ q d) :
    k < q ∧ (d:ℝ) ≤ D ∧ √D/M < circ (ξ-(k:ℝ)/q) ∧ denom q k = d := by
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  obtain ⟨hk,hd,hh⟩ := mem_filter.mp hk
  exact ⟨mem_range.mp hk,he ▸ hd,hh,he⟩

lemma num_lt (hk : k ∈ fiber M D ξ q d) : numer q k < d :=
  (unit_iff.mp (num_unit (info hk).1)).1.trans_eq (info hk).2.2.2

lemma num_inj (ha : a ∈ fiber M D ξ q d) (hb : b ∈ fiber M D ξ q d)
    (he : numer q a = numer q b) : a = b := by
  have hp := Nat.zero_lt_of_lt (info ha).1
  calc
    _ = liftNum q (denom q a) (numer q a) := (lift_num hp _).symm
    _ = b := by rw [he,(info ha).2.2.2,← (info hb).2.2.2,lift_num hp]

lemma near_card (hq : 0 < q) :
    ((fiber M D ξ q d).filter fun k : ℕ => 2*d*circ (ξ-(k:ℝ)/q) < 1).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨hb,h'⟩ := mem_filter.mp hb
  rw [num_frac hq,(info ha).2.2.2] at h
  rw [num_frac hq,(info hb).2.2.2] at h'
  exact num_inj ha hb (same_grid (num_lt ha) (num_lt hb) (ξ := ξ) (by linarith))

lemma fiber_sum (hq : 0 < q) (hj : Segment M J) (hm : 0 < M) (hD : 0 < D) (ξ : ℝ) (d : ℕ) :
    ∑ k ∈ fiber M D ξ q d, ‖waveWeight q ξ J k‖ ≤ (M/√D + D^2)/q := by
  rcases (fiber M D ξ q d).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]; positivity
  have hd := (info ha).2.1; have hd' := Nat.zero_lt_of_lt (num_lt ha)
  have hc : (fiber M D ξ q d).card ≤ d := by
    refine le_trans (card_le_card_of_injOn (t := range d) (numer q)
      (fun _ hk => mem_range.mpr (num_lt hk)) (fun _ h _ h' he => num_inj h h' he))
      (card_range _).le
  rw [← sum_filter_add_sum_filter_not (p := fun k : ℕ => 2*d*circ (ξ-(k:ℝ)/q) < 1),add_div]
  refine add_le_add ?_ ?_
  · refine (sum_pos_bound (X := M/√D/q) (fun k hk =>
      wave_away hq hj (by positivity) ?_)).trans (mul_le_of_le_one_left
        (by positivity) (by exact_mod_cast near_card hq))
    have hh := (info (mem_filter.mp hk).1).2.2.1
    rw [div_lt_iff₀ hm] at hh
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [sqrt_pos.mpr hD]
  · refine (sum_pos_bound (X := d/q) (fun _ hk =>
      wave_away hq hj (by positivity) (not_lt.mp (mem_filter.mp hk).2))).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul (Nat.cast_le.mpr <|
      (card_filter_le ..).trans hc) (le_refl _) (by positivity) (by positivity)).trans
        (by rw [sq];gcongr)) (by positivity)

end Minor

theorem small_error (hL : Scale X L) (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hj : Segment M J) (hm : 0 < M) (hD : 0 < D) (ξ : ℝ) (c n : ℕ) :
    ‖smallError M D ξ q c J n‖ ≤ L*((M/√D+D^2)/q)*2 := by
  have hh (k : ℕ) (_ : k ∈ smallSet M D ξ q) : denom q k ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨den_dvd ..,hq.ne'⟩
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (fun k _ => le_trans (norm_mul ..).le
    (mul_le_mul_of_nonneg_left (center_two hq c k n) (norm_nonneg _)))).trans ?_
  rw [← sum_mul,← sum_fiberwise_of_maps_to hh]
  exact mul_le_mul_of_nonneg_right ((sum_pos_bound (fun d _ =>
    Minor.fiber_sum hq hj hm hD ξ d)).trans
      (mul_le_mul_of_nonneg_right (hL.divisors hx) (by positivity))) (by norm_num)
