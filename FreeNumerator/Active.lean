module

public import FreeNumerator.Heights

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Numerators Real 
namespace Batch
variable {S : Finset Tr} {s : Finset ℕ} {rows : Rows} {X A B W U H R L : ℝ}
  {a : ℕ} {z : List4} {T : Finset List4} (h : Batch S s rows X A B W U H R)
include h

def diff (r : Row a) (b v : ℕ) : ℤ := r.p - ((r.d*v : ℕ):ℤ)*b

theorem profiles (hL : Scale (X^8) L) (ha : a ∈ s) (b : ℕ) :
    Profiles (S.filter ((rows a).ok b)) U H L := by
  have hv := h.valid a ha
  have eq (t : Tr) (ht : t ∈ S.filter ((rows a).ok b)) :
      diff (rows a) b t.v = t.r * ((rows a).n b t : ℤ) :=
    (mem_filter.mp ht).2.2.2.2.2.2.eq
  have hn (t : Tr) (ht : t ∈ S.filter ((rows a).ok b)) :
      (rows a).n b t ∈ box (rows a).N := (mem_filter.mp ht).2.2.2.2.2.2.range
  have hf : Feasible (S.filter ((rows a).ok b)) U H (diff (rows a) b) := by
    refine ⟨⟨h.win.range.1,h.win.range.2.1⟩,fun t ht => hv.prime t (mem_filter.mp ht).1,
      fun t ht => h.win.large t (mem_filter.mp ht).1,
      fun t ht => h.win.small t (mem_filter.mp ht).1,
      fun t ht => h.win.freq t (mem_filter.mp ht).1,?_,?_⟩
    · intro t ht he
      obtain ⟨ht,ho⟩ := mem_filter.mp ht
      have hh := (Nat.coprime_mul_iff_right.mp (hv.rv t ht ho.1)).2.symm
      exact ((hv.prime t ht).coprime_iff_not_dvd.mp hh) (Int.natCast_dvd.mp he)
    · intro t ht
      rw [eq t ht]
      exact ⟨dvd_mul_right ..,mul_ne_zero (hv.nonzero t (mem_filter.mp ht).1)
        (by exact_mod_cast (pos_box (hn t ht)).ne')⟩
  apply hf.profiles hL
  intro t ht
  rw [eq _ ht,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((rows a).n b t))]
  refine le_trans (mul_le_mul (((h.win.rad t (mem_filter.mp ht).1).trans h.rmax).trans h.xe)
    (((le_box (h.n _ ha).1 (hn _ ht)).trans (h.n _ ha).2).trans h.xe) (by positivity)
    hL.xpos.le) ?_
  rw [← sq]
  exact hL.xpow (by decide)

theorem direct (hL : Scale (X^8) L) (ha : a ∈ s) (ht : T ⊆ lists S)
    (hc : ∀ b : ℕ, ∀ D ⊆ T, D ⊆ quads (S.filter ((rows a).ok b)) →
      (D.card : ℝ) ≤ L^14 * U^2 * H^2) :
    ∑ z ∈ T, ‖(rows a).bsum B z‖ ≤ 2*B * (L^14*U^2*H^2) := by
  have hl := hL.pos
  refine le_trans (sum_le_sum (s := T) (fun z _ => norm_sum_le (box B) ((rows a).test z))) ?_
  rw [sum_comm]
  refine le_trans (sum_pos_bound (X := L^14*U^2*H^2) ?_)
    (mul_le_mul_of_nonneg_right (card_box h.bpos) (by positivity))
  intro b _
  let D := T.filter (fun z => ∀ t ∈ parts z, (rows a).ok b t)
  have he : ∑ z ∈ T, ‖(rows a).test z b‖ = ∑ z ∈ D, ‖(rows a).test z b‖ := by
    symm
    exact sum_subset (filter_subset ..) fun z hz hn =>
      by rw [Row.off (fun h => hn (mem_filter.mpr ⟨hz,h⟩)),norm_zero]
  rw [he]
  refine (sum_pos_bound fun z hz => Row.test_bound (h.valid _ ha)
    (mem_filter.mp (ht (mem_filter.mp hz).1)).1 b).trans ?_
  rw [mul_one]
  refine hc b D (filter_subset ..) fun z hz => mem_all.mpr fun t htt => ?_
  exact mem_filter.mpr ⟨mem_all.mp (mem_filter.mp (ht (mem_filter.mp hz).1)).1 _ htt,
    (mem_filter.mp hz).2 t htt⟩

theorem flat (hL : Scale (X^8) L) (ha : a ∈ s) (ht : T ⊆ lists S)
    (hc : ∀ z ∈ T, F z = 0 ∧ G z = 0) :
    ∑ z ∈ T, ‖(rows a).bsum B z‖ ≤ 2*B * (L^14*U^2*H^2) :=
  h.direct hL ha ht fun b _ hD hq => flat_bound (h.profiles hL ha b) hL
    (h.small.trans h.xe) hq (fun z hz => hc z (hD hz))

theorem chosen (hL : Scale (X^8) L) (ha : a ∈ s) (ht : T ⊆ lists S)
    (hx : ∀ z ∈ T, ¬exceptional z)
    {i : List4} (hi : i ∈ lists S) (hi' : F i ≠ 0) (hd : ∀ z ∈ T, det F G i z = 0) :
    ∑ z ∈ T, ‖(rows a).bsum B z‖ ≤ 2*B * (L^14*U^2*H^2) := by
  apply h.direct hL ha ht
  intro b D hD hq
  have hg : |((-G i : ℤ) : ℝ)| ≤ X^8 := by rw [Int.cast_neg,abs_neg]; exact h.g hi
  refine hit_bound (h.profiles hL ha b) hL (h.small.trans h.xe) hg (h.f hi) hi' ?_ ?_
  · intro z hz
    refine mem_all.mpr fun t htt => mem_filter.mpr ⟨mem_all.mp (hq hz) t htt,?_⟩
    intro he
    have ed := hd z (hD hz)
    unfold det at ed
    apply hx z (hD hz)
    refine ⟨t,htt,?_⟩
    apply mul_left_cancel₀ hi'
    linear_combination ed - F z * he
  · intro z hz
    have ed := hd z (hD hz)
    unfold det at ed
    linear_combination ed
