module

public import FreeNumerator.Basic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

variable {ι κ μ : Type*} {s : Finset ι} {t : Finset κ} {U L H : ℝ} {a : ℕ}

theorem count_fibers [DecidableEq κ] (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t)
    (h : ∀ k ∈ t, ((s.filter (fun i => g i = k)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ (t.card : ℝ) * L := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := t) (fun i hi => hg i hi),Nat.cast_sum]
  exact sum_pos_bound h

theorem count_fibers_le [DecidableEq κ] (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t) (ht : (t.card : ℝ) ≤ U)
    (hL : 0 ≤ L) (h : ∀ k ∈ t, ((s.filter (fun i => g i = k)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ U * L :=
  (count_fibers g hg h).trans (mul_le_mul_of_nonneg_right ht hL)

theorem count_pair {r : Finset (ι × κ)} (hr : ∀ i ∈ r, i.1 ∈ s ∧ i.2 ∈ t)
    (hs : (s.card : ℝ) ≤ U) (ht : (t.card : ℝ) ≤ L) :
    (r.card : ℝ) ≤ U * L := by
  have hh : r ⊆ s ×ˢ t := fun i hi => mem_product.mpr (hr i hi)
  have := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hh)
  rw [card_product,Nat.cast_mul] at this
  exact this.trans (mul_le_mul hs ht (by positivity) ((Nat.cast_nonneg _).trans hs))

theorem count_inj (g : ι → κ) (hg : ∀ i ∈ s, g i ∈ t)
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j)
    (ht : (t.card : ℝ) ≤ U) : (s.card : ℝ) ≤ U :=
  (Nat.cast_le.mpr (card_le_card_of_injOn g (fun i h => hg i h)
    (fun i h j k e => hi i h j k e))).trans ht

theorem count_or (p : ι → Prop) [DecidablePred p]
    (hp : ((s.filter p).card : ℝ) ≤ U) (hq : ((s.filter (fun i => ¬p i)).card : ℝ) ≤ L) :
    (s.card : ℝ) ≤ U + L := by
  rw [← card_filter_add_card_filter_not (s := s) p, Nat.cast_add]
  exact add_le_add hp hq

theorem card_le_image_pair {s : Finset ι} {t : Finset κ} {u : Finset μ}
    (g : ι → κ) (f : ι → μ) (hg : ∀ i ∈ s, g i ∈ t) (hf : ∀ i ∈ s, f i ∈ u)
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j → i = j)
    (ht : (t.card : ℝ) ≤ U) (hu : (u.card : ℝ) ≤ L) : (s.card : ℝ) ≤ U * L :=
  count_inj (fun i => (g i, f i)) (t := t ×ˢ u) (fun i h => mem_product.mpr ⟨hg i h,hf i h⟩)
    (fun i h j k e => hi i h j k (Prod.mk.inj e).1 (Prod.mk.inj e).2)
    (count_pair (fun _ h => mem_product.mp h) ht hu)

def signs (n : ℤ) := (n.natAbs.divisors.image (fun i : ℕ => (i : ℤ))) ∪
  (n.natAbs.divisors.image fun i : ℕ => -(i : ℤ))

lemma mem_signs {r n : ℤ} (hn : n ≠ 0) : r ∈ signs n ↔ r ∣ n := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    · exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hi)
    · exact neg_dvd.mpr (Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hi))
  · intro h
    have hh := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr hn⟩
    rcases Int.natAbs_eq r with e | e
    · exact mem_union_left _ (mem_image.mpr ⟨_,hh,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hh,e.symm⟩)

lemma card_signs {n : ℤ} (ht : (n.natAbs.divisors.card : ℝ) ≤ L) :
    ((signs n).card : ℝ) ≤ 2 * L := by
  unfold signs
  have h := (card_union_le (n.natAbs.divisors.image fun i : ℕ => (i:ℤ))
    (n.natAbs.divisors.image fun i : ℕ => -(i:ℤ))).trans (Nat.add_le_add card_image_le card_image_le)
  rw [two_mul]
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add]; exact add_le_add ht ht)
