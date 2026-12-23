module

public import FreeNumerator.Regions

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Mesh
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
open FreeNumerator.Tree
variable {h : ℕ → ℝ} {hs : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}


theorem front_split (hm : 0 ≤ M) (J : Finset ℕ) (u : ℝ) (i j : ℕ) (f : ℕ → F) :
    ∑ m ∈ front (bandJ M J i j) u, f m =
      (∑ m ∈ front (bandJ M J (i+1) (2*j)) u, f m) +
      (∑ m ∈ front (bandJ M J (i+1) (2*j+1)) u, f m) := by
  simp only [front,bandJ,split_cell hm i j,inter_union_distrib_left,filter_union]
  rw [sum_union]
  exact (Tree.disjoint hm _ (by omega)).mono
    ((filter_subset ..).trans (inter_subset_right ..))
    ((filter_subset ..).trans (inter_subset_right ..))

lemma front_full {t : ℝ} (hh : edge M i (j+1) ≤ t) (J : Finset ℕ) :
    front (bandJ M J i j) t = bandJ M J i j :=
  filter_true_of_mem fun _ hm => (mem_cell.mp (mem_inter.mp hm).2).2.2.trans hh

lemma front_empty {t : ℝ} (hh : t ≤ edge M i j) (J : Finset ℕ) :
    front (bandJ M J i j) t = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hm =>
    ((mem_cell.mp (mem_inter.mp (mem_filter.mp hm).1).2).2.1).not_ge ((mem_filter.mp hm).2.trans hh)

def piece (M : ℝ) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i j : ℕ) := domain β (restI M I h i j) (bandJ M J i j) h g

def step (M : ℝ) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i j : ℕ) := rectangle β (stepI M I h i j) (stepJ M J i j) g

def fringe (M : ℝ) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i : ℕ) := ∑ j ∈ axis i, piece M β I J h g i j

def layer (M : ℝ) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i : ℕ) := ∑ j ∈ axis i, step M β I J h g i j

theorem piece_split (hm : 0 ≤ M) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i j : ℕ) :
    piece M β I J h g i j = step M β I J h g i j +
      (piece M β I J h g (i+1) (2*j) + piece M β I J h g (i+1) (2*j+1)) := by
  simp only [piece,step,domain,rectangle,restI,stepI,stepJ,bandI,sum_filter,← sum_add_distrib,
    edge_double,edge_next]
  refine sum_congr rfl fun n _ => ?_
  have h1 := edge_mono hm (i+1) (Nat.le_succ (2*j))
  have h2 := edge_mono hm (i+1) (Nat.le_succ (2*j+1))
  rw [edge_double] at h1; rw [edge_next] at h2
  rw [front_split hm J _ i j]
  rcases lt_or_ge (h n) (edge M (i+1) (2*j+1)) with hh|hh
  · have hh' := hh.trans_le h2
    simp [hh,hh.not_ge,hh',front_empty hh.le]
  · have hh' := h1.trans hh
    simp [hh,hh.not_gt,hh',front_full hh,mul_add]
    split <;> simp

theorem fringe_split (hm : 0 ≤ M) (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ)
    (g : ℕ → ℕ → ℂ) (i : ℕ) :
    fringe M β I J h g i = layer M β I J h g i + fringe M β I J h g (i+1) := by
  unfold fringe layer
  rw [Tree.pairs,← sum_add_distrib]
  exact sum_congr rfl fun j _ => piece_split hm ..

theorem at_root (hm : 0 ≤ M) (hj : Segment M J) (β : ℕ → ℂ) (I : Finset ℕ)
    (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) :
    domain β I J h g = rectangle β (baseI M I h) J g + fringe M β I J h g 0 := by
  have he : bandJ M J 0 0 = J := by rw [bandJ,root hm,inter_eq_left.mpr hj.sub]
  have hr : edge M 0 (0+1) = 2*M := edge_last M 0
  simp only [fringe,axis,pow_zero,sum_range_one,piece,he,restI,bandI,edge_first,hr,baseI,domain,
    rectangle,sum_filter (s := I),← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rcases lt_or_ge (h n) M with h0|h0
  · have hJ : front J (h n) = ∅ := by rw [← he,front_empty (by rw [edge_first];exact h0.le)]
    simp [h0.not_ge,hJ,show ¬2*M ≤ h n by linarith]
  rcases lt_or_ge (h n) (2*M) with h2|h2
  · simp [h0,h2,h2.not_ge]
  · have hJ : front J (h n) = J := filter_true_of_mem fun _ hk => (le_box hm (hj.sub hk)).trans h2
    simp [h2,h2.not_gt,hJ]

theorem split_domain (hm : 0 ≤ M) (hj : Segment M J) (β : ℕ → ℂ) (I : Finset ℕ)
    (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) (i : ℕ) :
    domain β I J h g = rectangle β (baseI M I h) J g +
      (∑ l ∈ range i, layer M β I J h g l) + fringe M β I J h g i := by
  induction i with
  | zero => rw [sum_range_zero,add_zero,at_root hm hj]
  | succ i ih => rw [ih,fringe_split hm _ _ _ _ _ i,sum_range_succ]; abel
