module

public import FreeNumerator.Assemblies

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
open FreeNumerator.Tree
variable {h : ℕ → ℝ} {hs : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}


def Steady (h : ℕ → ℝ) :=
  MonotoneOn h (Set.Ioi 0) ∨ AntitoneOn h (Set.Ioi 0)

def front (J : Finset ℕ) (u : ℝ) := J.filter fun m : ℕ => (m:ℝ) ≤ u

def domain (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ front J (h n), g m n

def product (β : ℕ → ℂ) (I J : Finset ℕ) (y : ℝ) (g : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ J.filter (fun m : ℕ => (m:ℝ)*n ≤ y), g m n

theorem steady_constant (u : ℝ) : Steady (fun _ => u) := Or.inl (fun _ _ _ _ _ => le_rfl)

theorem steady_product {y : ℝ} (hy : 0 ≤ y) : Steady (fun n => y/n) := by
  refine Or.inr fun a ha b _ hab => div_le_div_of_nonneg_left hy ?_ (Nat.cast_le.mpr hab)
  exact Nat.cast_pos.mpr ha

theorem domain_product (hi : Segment N I) (β : ℕ → ℂ) (J : Finset ℕ) (y : ℝ)
    (g : ℕ → ℕ → ℂ) :
    domain β I J (fun n => y/n) g = product β I J y g := by
  refine sum_congr rfl fun n hn => ?_
  have hp := pos_box (hi.sub hn)
  simp only [front,le_div_iff₀ (by positivity : 0 < (n:ℝ))]

theorem domain_rectangle (hm : 0 ≤ M) (hj : Segment M J) (β : ℕ → ℂ) (I : Finset ℕ)
    (g : ℕ → ℕ → ℂ) : domain β I J (fun _ => 2*M) g = rectangle β I J g := by
  have he : front J (2*M) = J := filter_true_of_mem fun _ hm' => le_box hm (hj.sub hm')
  rw [domain,rectangle,he]

lemma Segment.front (hj : Segment M J) (u : ℝ) : Segment M (FreeNumerator.front J u) := by
  refine ⟨(filter_subset ..).trans hj.sub,fun a ha b hb k hl hu => mem_filter.mpr ?_⟩
  exact ⟨hj.between a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 k hl hu,
    (Nat.cast_le.mpr hu).trans (mem_filter.mp hb).2⟩

lemma Segment.inter (hj : Segment M J) (hi : Segment M I) : Segment M (J ∩ I) := by
  refine ⟨(inter_subset_left ..).trans hj.sub,fun a ha b hb k hl hu => mem_inter.mpr ?_⟩
  exact ⟨hj.between a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 k hl hu,
    hi.between a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 k hl hu⟩

lemma Segment.by_height {P : ℝ → Prop} [DecidablePred P]
    (hs : Steady h) (hi : Segment N I)
    (hp : ∀ a b t, P a → P b → a ≤ t → t ≤ b → P t) :
    Segment N (I.filter fun n => P (h n)) := by
  refine ⟨(filter_subset ..).trans hi.sub,fun a ha b hb k hl hu => mem_filter.mpr ?_⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hk := hi.between a ha b hb k hl hu
  have ha0 := pos_box (hi.sub ha); have hb0 := pos_box (hi.sub hb); have hk0 := pos_box (hi.sub hk)
  refine ⟨hk,?_⟩
  rcases hs with hs|hs
  · exact hp _ _ _ ha' hb' (hs ha0 hk0 hl) (hs hk0 hb0 hu)
  · exact hp _ _ _ hb' ha' (hs hk0 hb0 hu) (hs ha0 hk0 hl)

namespace Mesh

def bandI (I : Finset ℕ) (h : ℕ → ℝ) (a b : ℝ) :=
  I.filter fun n => a ≤ h n ∧ h n < b

def baseI (M : ℝ) (I : Finset ℕ) (h : ℕ → ℝ) :=
  I.filter fun n => 2*M ≤ h n

def bandJ (M : ℝ) (J : Finset ℕ) (i j : ℕ) := J ∩ cell M i j

def restI (M : ℝ) (I : Finset ℕ) (h : ℕ → ℝ) (i j : ℕ) :=
  bandI I h (edge M i j) (edge M i (j+1))

def stepI (M : ℝ) (I : Finset ℕ) (h : ℕ → ℝ) (i j : ℕ) :=
  bandI I h (edge M (i+1) (2*j+1)) (edge M i (j+1))

def stepJ (M : ℝ) (J : Finset ℕ) (i j : ℕ) := bandJ M J (i+1) (2*j)

lemma band_segment (hs : Steady h) (hi : Segment N I) (a b : ℝ) : Segment N (bandI I h a b) :=
  Segment.by_height (P := fun x => a ≤ x ∧ x < b) hs hi fun _ _ _ h h' hu hv =>
    ⟨h.1.trans hu,hv.trans_lt h'.2⟩

lemma base_segment (hs : Steady h) (hi : Segment N I) (M : ℝ) : Segment N (baseI M I h) :=
  Segment.by_height (P := fun x => 2*M ≤ x) hs hi fun _ _ _ h _ hu _ => h.trans hu

lemma bandJ_segment (hj : Segment M J) (i j : ℕ) : Segment M (bandJ M J i j) :=
  hj.inter (cell_segment ..)

lemma rest_unique (hm : 0 ≤ M) (ha : n ∈ restI M I h i a) (hb : n ∈ restI M I h i b) : a = b := by
  obtain ⟨_,ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨_,hb,hb'⟩ := mem_filter.mp hb
  exact le_antisymm (le_of_not_gt fun h => (hb'.trans_le ((edge_mono hm i h).trans ha)).false)
    (le_of_not_gt fun h => (ha'.trans_le ((edge_mono hm i h).trans hb)).false)

lemma step_sub (hm : 0 ≤ M) : stepI M I h i j ⊆ restI M I h i j := by
  intro n hn
  obtain ⟨hn,ha,hb⟩ := mem_filter.mp hn
  have he := edge_mono hm (i+1) (Nat.le_succ (2*j))
  rw [edge_double] at he
  exact mem_filter.mpr ⟨hn,he.trans ha,hb⟩
