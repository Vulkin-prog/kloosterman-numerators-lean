module

public import FreeNumerator.Recode

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


/-- Amplitude with the outer weights suppressed and u fixed. -/
def chunk (P : Finset ℕ) (N H : ℝ) (d : Block) (x y a b u : ℕ) :=
  ∑ v ∈ P, if Safe x y a b u v then corr d N H (x*a) u (y*b) v else 0

theorem chunk_id (P : Finset ℕ) (N H : ℝ) (d : Block) (x y a b u : ℕ) :
    chunk P N H d x y a b u =
    ∑ j ∈ freqs H, conj (d.γ (y*b) j) * channel P N H d x y a b u j := by
  simp only [channel,cells,sum_filter,sum_product,mul_sum]
  rw [sum_comm (t := P),chunk]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (t := box N),corr,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun n _ => ?_
  unfold Block.waves
  rw [map_sum,mul_sum]
  by_cases hs : Safe x y a b u v
  · rw [ite_eq_left hs]
    by_cases hm : meetAt (x*a) u (y*b) v n
    · rw [ite_eq_left hm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun l _ => ?_
      by_cases hg : d.γ (x*a) l = 0
      · simp [Block.wave,keep,hg]
      · rw [ite_eq_left (show keep d x y a b u (v,n,l) from ⟨hs,hm,hg⟩),
          Block.wave,Block.wave,map_mul]; ring
    · simp [keep,hm]
  · simp [keep,hs]

lemma chunk_off (P : Finset ℕ) (N H : ℝ) (d : Block) (b : ℕ)
    (h : ¬ Fixed x y a u) : chunk P N H d x y a b u = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right (fun hs => h hs.fixed)

lemma chunk_empty (h : Stage d P X Q N H U R) (hx : 0 < x)
    (ha : x*a ∈ box Q) (hb : y*b ∈ box Q) (hu : u ∈ P)
    (hr : ¬1 ≤ R / g x y) : chunk P N H d x y a b u = 0 := by
  rw [chunk_id]
  have he : cells P N H d x y a b u = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    have ht := (pack_data h hx ha hb hu 0 hi).1
    obtain ⟨hm,hz⟩ := mem_filter.mp (triple_mem.mp ht).2.1
    have := h.rp
    apply hr
    refine le_trans ?_ ((band_iff (by positivity)).mp hm)
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr hz
  simp [channel,he]

theorem chunk_le (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (ha : a ∈ firsts Q x y u) (hb : b ∈ box (Q/y)) (hu : u ∈ P) :
    ‖chunk P N H d x y a b u‖ ≤
      Sample.inner (triples P H (R / g x y)) (rows d N x y u) H a b (unitD d x y u b)
        (d.k (y*b)) (ζ d y b) := by
  rw [chunk_id]
  refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_conj,channel_poly h hx hy ha hb hu j]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (h.block.bounded _ ((in_scaled h.qp.le hy).mp hb) _ hj)
