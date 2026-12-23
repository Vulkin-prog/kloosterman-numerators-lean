module

public import FreeNumerator.Small

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Bands
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {r : ℕ × Bool} {S : Finset ℕ}


def off (q : ℕ) (ξ : ℝ) (k : ℕ) : ℤ :=
  k + (q:ℤ)*round (ξ-(k:ℝ)/q) - round (q*ξ)

def tag (h : ℤ) := (Nat.log 2 h.natAbs,decide (h < 0))
def width (r : ℕ × Bool) : ℕ := 2^r.1
def start (r : ℕ × Bool) : ℤ :=
  if r.2 then 1-2*(width r : ℤ) else width r
def labels (X : ℝ) := levels X ×ˢ (univ : Finset Bool)

lemma width_pos (r : ℕ × Bool) : 0 < width r := by unfold width; positivity
lemma width_one (r : ℕ × Bool) : 1 ≤ (width r:ℝ) := by exact_mod_cast width_pos r

lemma labels_card (hL : Scale X L) : ((labels X).card:ℝ) ≤ L^3 := by
  rw [labels,card_product,Nat.cast_mul,pow_succ]
  refine mul_le_mul (level_card hL hL.xpos.le le_rfl) ?_ (by positivity) (sq_nonneg _)
  simp; exact le_trans (by norm_num) hL.large

lemma off_mod (q : ℕ) (ξ : ℝ) (k : ℕ) :
    ((round (q*ξ)+off q ξ k:ℤ):ZMod q) = k := by
  simp [off]

lemma off_inj (ha : a < q) (hb : b < q) (he : off q ξ a = off q ξ b) : a = b :=
  ((natCast_eq_natCast_iff a b q).mp (by rw [← off_mod q ξ a,he,off_mod])).eq_of_lt_of_lt ha hb

theorem off_close (hq : 0 < q) (ξ : ℝ) (k : ℕ) :
    |(off q ξ k:ℝ)| ≤ q*circ (ξ-(k:ℝ)/q) + 1/2 := by
  have he : (off q ξ k:ℝ) = (q*ξ - round (q*ξ)) -
      q*((ξ-(k:ℝ)/q)-round (ξ-(k:ℝ)/q)) := by
    unfold off; push_cast; field_simp; ring
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q),add_comm]
  exact add_le_add le_rfl (abs_sub_round _)

theorem off_le (hq : 0 < q) (ξ : ℝ) (k : ℕ) : ((off q ξ k).natAbs:ℝ) ≤ (q:ℝ) := by
  have hh := off_close hq ξ k
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hb : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hc : circ (ξ-(k:ℝ)/q) ≤ 1/2 := abs_sub_round _
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

theorem mag {h : ℤ} (hh : h ≠ 0) : width (tag h) ≤ h.natAbs ∧ h.natAbs < 2*width (tag h) := by
  refine ⟨Nat.pow_log_le_self _ (by omega),?_⟩
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h.natAbs
  rwa [pow_succ'] at this

theorem tag_mem (hq : 0 < q) (hx : (q:ℝ) ≤ X) (h : off q ξ k ≠ 0) :
    tag (off q ξ k) ∈ labels X := by
  let t := (off q ξ k).natAbs
  have hh : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by unfold t; omega)
  obtain ⟨j,hj,h1,h2⟩ := exists_level hh ((off_le hq ξ k).trans hx)
  have he : Nat.log 2 t = j := Nat.log_eq_of_pow_le_of_lt_pow
    (by exact_mod_cast h1) (by rw [pow_succ']; exact_mod_cast h2)
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  change Nat.log 2 t ∈ _
  rw [he]; exact mem_range.mpr ((Nat.lt_succ_self j).trans (mem_range.mp hj))

def strip (q : ℕ) (ξ : ℝ) (S : Finset ℕ) (r : ℕ × Bool) :=
  S.filter fun k => off q ξ k ≠ 0 ∧ tag (off q ξ k) = r

def spot (q : ℕ) (ξ : ℝ) (k : ℕ) (r : ℕ × Bool) :=
  (off q ξ k - start r).toNat

theorem tag_range {h : ℤ} (hh : h ≠ 0) :
    start (tag h) ≤ h ∧ h < start (tag h) + (width (tag h):ℤ) := by
  have he := mag hh
  unfold start
  change (if decide (h < 0) then _ else _) ≤ h ∧ h < (if decide (h < 0) then _ else _)+_
  split <;> simp_all only [decide_eq_true_eq,not_lt] <;> omega

theorem spot_info (hk : k ∈ strip q ξ S r) :
    spot q ξ k r < width r ∧ start r + (spot q ξ k r:ℤ) = off q ξ k := by
  obtain ⟨_,hh,rfl⟩ := mem_filter.mp hk
  have := tag_range hh
  unfold spot; omega

theorem spot_inj (hs : S ⊆ range q) (ha : a ∈ strip q ξ S r) (hb : b ∈ strip q ξ S r)
    (he : spot q ξ a r = spot q ξ b r) : a = b :=
  off_inj (ξ := ξ) (mem_range.mp (hs (mem_filter.mp ha).1)) (mem_range.mp (hs (mem_filter.mp hb).1))
    (by rw [← (spot_info ha).2,he,(spot_info hb).2])

theorem strip_card (hs : S ⊆ range q) (ξ : ℝ) (r : ℕ × Bool) :
    (strip q ξ S r).card ≤ width r :=
  le_trans (card_le_card_of_injOn (t := range (width r)) (fun k => spot q ξ k r)
    (fun _ hk => mem_range.mpr (spot_info hk).1) (fun _ ha _ hb => spot_inj hs ha hb))
    (card_range _).le

theorem strip_weight (hq : 0 < q) (hj : Segment M J) (hk : k ∈ strip q ξ S r) :
    ‖waveWeight q ξ J k‖ ≤ (width r:ℝ)⁻¹ := by
  obtain ⟨_,hh,rfl⟩ := mem_filter.mp hk
  have hp := width_pos (tag (off q ξ k))
  have hm : (width (tag (off q ξ k)):ℝ) ≤ (off q ξ k).natAbs := by exact_mod_cast (mag hh).1
  rw [← Int.cast_natCast (off q ξ k).natAbs,Int.natCast_natAbs,Int.cast_abs] at hm
  rw [← one_div,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (weight_distance hq hj ξ k)
  linarith [width_one (tag (off q ξ k)),off_close hq ξ k]

def central (q : ℕ) (ξ : ℝ) (S : Finset ℕ) := S.filter fun k => off q ξ k = 0

theorem central_card (hs : S ⊆ range q) (ξ : ℝ) : (central q ξ S).card ≤ 1 :=
  card_le_one.mpr fun _ h _ h' => off_inj (mem_range.mp (hs (mem_filter.mp h).1))
    (mem_range.mp (hs (mem_filter.mp h').1)) ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

theorem split_bands {A : Type*} [AddCommMonoid A] (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (ξ : ℝ) (S : Finset ℕ) (f : ℕ → A) :
    ∑ k ∈ S, f k = (∑ k ∈ central q ξ S, f k) +
      ∑ r ∈ labels X, ∑ k ∈ strip q ξ S r, f k := by
  have ht (k : ℕ) (hk : k ∈ S.filter fun u => off q ξ u ≠ 0) :
      tag (off q ξ k) ∈ labels X := tag_mem hq hx (mem_filter.mp hk).2
  calc
    _ = _ := (sum_filter_add_sum_filter_not S (fun k => off q ξ k = 0) f).symm
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to ht f]
      simp only [filter_filter,strip,central,ne_eq]
