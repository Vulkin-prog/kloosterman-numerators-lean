module

public import FreeNumerator.Mesh

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Tree
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]


def chosen (Y : ℝ) (I : Finset ℕ) (i j : ℕ) : Prop :=
  (cell Y i j).Nonempty ∧ cell Y i j ⊆ I ∧ (i = 0 ∨ ¬cell Y (i-1) (j/2) ⊆ I)
def nodes (Y : ℝ) (I : Finset ℕ) (i : ℕ) := (axis i).filter (chosen Y I i)

theorem no_middle (hy : 0 ≤ Y) (hi : Segment Y I) (ha : a ∈ nodes Y I i)
    (hb : b ∈ nodes Y I i) (hj : j ∈ nodes Y I i) (hl : a < j) (hu : j < b) : False := by
  obtain ⟨hb0,⟨v,hv⟩,hb,_⟩ := mem_filter.mp hb
  obtain ⟨_,⟨u,ht⟩,ha,_⟩ := mem_filter.mp ha
  obtain ⟨_,_,hj,hd⟩ := mem_filter.mp hj
  cases i with
  | zero => simp [axis] at hb0; omega
  | succ i =>
    have hnot := hd.resolve_left (by omega)
    apply hnot
    rw [Nat.add_sub_cancel,split_cell hy]
    intro n hn
    obtain ⟨k,hk,hk'⟩ : ∃ k, n ∈ cell Y (i+1) k ∧ a ≤ k ∧ k ≤ b := by
      rcases mem_union.mp hn with h|h
      · exact ⟨_,h,by omega⟩
      · exact ⟨_,h,by omega⟩
    rcases hk'.1.eq_or_lt with rfl|ha'
    · exact ha hk
    rcases hk'.2.eq_or_lt with rfl|hb'
    · exact hb hk
    exact hi.between u (ha ht) v (hb hv) n (ordered hy ha' ht hk).le (ordered hy hb' hk hv).le

theorem nodes_card (hy : 0 ≤ Y) (hi : Segment Y I) (i : ℕ) :
    (nodes Y I i).card ≤ 2 := by
  let s := nodes Y I i
  rcases s.eq_empty_or_nonempty with h|h
  · change s.card ≤ _; simp [h]
  refine le_trans (card_le_card (t := {s.min' h,s.max' h}) ?_) card_le_two
  intro j hj
  simp only [mem_insert,mem_singleton]
  by_contra! hh
  exact no_middle hy hi (min'_mem _ _) (max'_mem _ _) hj
    (lt_of_le_of_ne (min'_le _ _ hj) hh.1.symm) (lt_of_le_of_ne (le_max' _ _ hj) hh.2)

def prior (Y : ℝ) (I : Finset ℕ) (f : ℕ → F) (i j : ℕ) :=
  if cell Y i j ⊆ I then ∑ n ∈ cell Y i j, f n else 0
def added (Y : ℝ) (I : Finset ℕ) (f : ℕ → F) (i j : ℕ) :=
  if chosen Y I i j then ∑ n ∈ cell Y i j, f n else 0

theorem added_eq (Y : ℝ) (I : Finset ℕ) (f : ℕ → F) (i j : ℕ) :
    added Y I f i j = if i = 0 ∨ ¬cell Y (i-1) (j/2) ⊆ I then prior Y I f i j else 0 := by
  unfold added prior chosen
  rcases (cell Y i j).eq_empty_or_nonempty with he|he
  · simp [he]
  simp only [he,true_and]
  split <;> split_ifs <;> first | rfl | tauto

theorem prior_split (hy : 0 ≤ Y) (I : Finset ℕ) (f : ℕ → F) (i j : ℕ) :
    prior Y I f i j +
      (added Y I f (i+1) (2*j) + added Y I f (i+1) (2*j+1)) =
    prior Y I f (i+1) (2*j) + prior Y I f (i+1) (2*j+1) := by
  rw [added_eq,added_eq,show 2*j/2=j by omega,show (2*j+1)/2=j by omega]
  by_cases hh : cell Y i j ⊆ I
  · have hs := hh
    rw [split_cell hy,union_subset_iff] at hs
    simp [hh,prior,hs.1,hs.2,sum_cell hy i j]
  · simp [hh,prior]

theorem partial_sum (hy : 0 ≤ Y) (I : Finset ℕ) (f : ℕ → F) (i : ℕ) :
    ∑ l ∈ range (i+1), ∑ j ∈ nodes Y I l, ∑ n ∈ cell Y l j, f n =
      ∑ j ∈ axis i, prior Y I f i j := by
  simp only [nodes,sum_filter]
  change (∑ l ∈ range (i+1), ∑ j ∈ axis l, added Y I f l j) = _
  induction i with
  | zero => simp [axis,added_eq]
  | succ i ih =>
    rw [sum_range_succ,ih,pairs,pairs,← sum_add_distrib]
    exact sum_congr rfl fun j _ => prior_split hy I f i j

theorem decompose (hy : 0 ≤ Y) (hi : I ⊆ box Y) (hd : Y ≤ (2:ℝ)^i) (f : ℕ → F) :
    ∑ n ∈ I, f n = ∑ l ∈ range (i+1), ∑ j ∈ nodes Y I l, ∑ n ∈ cell Y l j, f n := by
  let g (n : ℕ) := if n ∈ I then f n else 0
  have he : ∑ n ∈ I, f n = ∑ n ∈ box Y, g n := by
    unfold g; rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi]
  rw [partial_sum hy,he,← sum_level hy i]
  refine sum_congr rfl fun j _ => ?_
  unfold prior
  split
  · rename_i h; exact sum_congr rfl fun _ hn => ite_eq_left (h hn)
  · rename_i h
    exact sum_eq_zero fun n hn => ite_eq_right fun hh => h fun _ hm => (single hd hn hm) ▸ hh
