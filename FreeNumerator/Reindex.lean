module

public import FreeNumerator.Common

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

variable {x y a b s t : ℕ} {Q X : ℝ}

def upto (X : ℝ) := Ioc 0 ⌊X⌋₊

lemma mem_upto (hx : 0 ≤ X) : x ∈ upto X ↔ 0 < x ∧ (x:ℝ) ≤ X := by
  rw [upto,mem_Ioc,Nat.le_floor_iff hx]

lemma upto_pos (hx : x ∈ upto X) : 0 < x := (mem_Ioc.mp hx).1

lemma upto_card (hx : 0 ≤ X) : ((upto X).card : ℝ) ≤ X := by
  rw [upto,Nat.card_Ioc,Nat.sub_zero]; exact Nat.floor_le hx

lemma upto_share (hq : 0 ≤ Q) (hs : s ∈ box Q) : share s t ∈ upto (2*Q) :=
  (mem_upto (by positivity)).mpr ⟨share_pos (pos_box hs),
    (Nat.cast_le.mpr <| Nat.le_of_dvd (pos_box hs) (share_dvd ..)).trans (le_box hq hs)⟩

def sameRad (Q : ℝ) := (upto (2*Q) ×ˢ upto (2*Q)).filter
  (fun p => p.1.primeFactors = p.2.primeFactors)

def both (p : ℕ × ℕ) := (share p.1 p.2,share p.2 p.1)

theorem both_mem (hq : 0 ≤ Q) (p : ℕ × ℕ) (hp : p ∈ box Q ×ˢ box Q) : both p ∈ sameRad Q := by
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨upto_share hq hs,upto_share hq ht⟩,?_⟩
  simp only [both,common_primes (pos_box hs) (pos_box ht),common_primes (pos_box ht) (pos_box hs)]
  exact inter_comm ..

variable {M : Type*} [AddCommMonoid M]
def part (Q : ℝ) (f : ℕ → ℕ → M) (x y : ℕ) :=
  ∑ a ∈ box (Q/x), ∑ b ∈ box (Q/y), if Split x y a b then f (x*a) (y*b) else 0

lemma part_sum (f : ℕ → ℕ → M) (Q : ℝ) (x y : ℕ) :
    part Q f x y = ∑ p ∈ box (Q/x) ×ˢ box (Q/y) with Split x y p.1 p.2, f (x*p.1) (y*p.2) := by
  rw [part,sum_filter,sum_product]

lemma split_back (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (he : x.primeFactors = y.primeFactors) (hp : Split x y a b) :
    both (x*a,y*b) = (x,y) :=
  Prod.ext (hp.share_first hx hy ha hb he) (hp.flip.share_first hy hx hb ha he.symm)

lemma part_fiber (hq : 0 ≤ Q) (f : ℕ → ℕ → M) (h : (x,y) ∈ sameRad Q) :
    part Q f x y = ∑ p ∈ box Q ×ˢ box Q with both p = (x,y), f p.1 p.2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  have hx := upto_pos (mem_product.mp hp).1
  have hy := upto_pos (mem_product.mp hp).2
  rw [part_sum]
  refine sum_bij' (fun p _ => (x*p.1,y*p.2)) (fun p _ => (rest p.1 p.2, rest p.2 p.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(in_scaled hq hx).mp ha,(in_scaled hq hy).mp hb⟩,
      split_back hx hy (pos_box ha) (pos_box hb) he hs⟩
  · intro p h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨rest_scaled hq ha,rest_scaled hq hb⟩,
      split_rest (pos_box ha) (pos_box hb)⟩
  · intro p h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨h1,h2⟩ := Prod.mk.inj (split_back hx hy (pos_box ha) (pos_box hb) he hs)
    dsimp only [rest]
    rw [h1,h2,Nat.mul_div_cancel_left _ hx,Nat.mul_div_cancel_left _ hy]
  · intro p h
    obtain ⟨h1,h2⟩ := Prod.mk.inj (mem_filter.mp h).2
    dsimp only
    rw [← h1,← h2,share_rest,share_rest]

theorem sum_parts (hq : 0 ≤ Q) (f : ℕ → ℕ → M) :
    ∑ s ∈ box Q, ∑ t ∈ box Q, f s t = ∑ p ∈ sameRad Q, part Q f p.1 p.2 := by
  rw [← sum_product',← sum_fiberwise_of_maps_to (both_mem hq)]
  exact sum_congr rfl fun p hp => (part_fiber hq f hp).symm

theorem flip_part (Q : ℝ) {f : ℕ → ℕ → ℂ} (h : ∀ s t, f t s = conj (f s t)) (x y : ℕ) :
    part Q f y x = conj (part Q f x y) := by
  simp only [part,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Split.swap,h (x*a) (y*b),apply_ite (conj : ℂ → ℂ),map_zero]
