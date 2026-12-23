module

public import FreeNumerator.ScalePower

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {X L Y W D : ℝ} {a : ℕ}

def levels (Y : ℝ) := range (⌊2*log Y⌋₊+2)
def dyads (Y : ℝ) := (levels Y).image fun j => (2:ℝ)^j/2
def cover (D Y : ℝ) := (dyads Y).filter fun W => D ≤ 2*W ∧ W < Y

theorem level_card (hL : Scale X L) (hp : 0 ≤ Y) (hy : Y ≤ X) :
    ((levels Y).card:ℝ) ≤ L^2 := by
  have hc := hL.large; norm_num at hc
  rw [levels,card_range,Nat.cast_add,Nat.cast_ofNat]
  by_cases hh : 1 ≤ Y
  · have hl := log_nonneg hh
    have := (log_le_log (zero_lt_one.trans_le hh) hy).trans hL.log
    nlinarith [Nat.floor_le (by positivity : 0 ≤ 2*log Y)]
  · have h0 := log_nonpos hp (not_le.mp hh).le
    rw [Nat.floor_of_nonpos (by linarith : 2*log Y ≤ 0),Nat.cast_zero]
    nlinarith

lemma exists_level (ha : 1 ≤ W) (hw : W ≤ Y) :
    ∃ j : ℕ, j+1 ∈ levels Y ∧ (2:ℝ)^j ≤ W ∧ W < 2*(2:ℝ)^j := by
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ)<2)
  have he := log_le_log (by positivity) (h1.trans hw)
  rw [log_pow] at he
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h; linarith
  have hh : (j:ℝ) ≤ 2*log Y := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨j,mem_range.mpr (by have := Nat.le_floor hh; omega),h1,?_⟩
  rwa [pow_succ'] at h2

theorem cover_mem (ha : 0 < a) (hd : D ≤ (a:ℝ)) (hy : (a:ℝ) ≤ Y) :
    ∃ W ∈ cover D Y, a ∈ box W := by
  obtain ⟨j,hj,h1,h2⟩ := exists_level (by exact_mod_cast ha : (1:ℝ) ≤ a) hy
  have he (i : ℕ) (hi : i ∈ levels Y) (h : (2:ℝ)^i/2 < a) (h' : (a:ℝ) ≤ 2^i) :
      ∃ W ∈ cover D Y, a ∈ box W :=
    ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hi,by constructor <;> linarith⟩,
      (mem_box (by positivity)).mpr (by constructor <;> linarith)⟩
  rcases h1.eq_or_lt with h|h
  · exact he j (mem_range.mpr ((Nat.lt_succ_self j).trans (mem_range.mp hj))) (by linarith [show (0:ℝ) < a by exact_mod_cast ha]) h.ge
  · exact he _ hj (by rw [pow_succ]; linarith) (by rw [pow_succ]; linarith)

theorem cover_card (hL : Scale X L) (h0 : 0 ≤ Y) (hy : Y ≤ X) :
    ((cover D Y).card : ℝ) ≤ L^2 :=
  (Nat.cast_le.mpr <| (card_filter_le ..).trans card_image_le).trans (level_card hL h0 hy)

theorem cover_pos (h : W ∈ cover D Y) : 0 < W := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  positivity
