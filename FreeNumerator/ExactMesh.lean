module

public import FreeNumerator.TransferAssembly

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}
variable {z : Data} {b : Layer ι} {V : ℕ → Finset ℕ} {S : Finset ℕ}


/-- Moving a real endpoint to the next half integer does not change
which integer points belong to its closed prefix. -/
def snap (h : ℕ → ℝ) (n : ℕ) := (⌊h n⌋:ℝ) + 1/2

theorem snap_le (h : ℕ → ℝ) (m n : ℕ) : (m:ℝ) ≤ snap h n ↔ (m:ℝ) ≤ h n := by
  constructor
  · intro hm
    have hh : (m:ℤ) < ⌊h n⌋ + 1 := by
      have hh : (m:ℝ) < ⌊h n⌋ + (1:ℝ) := by unfold snap at hm; linarith
      exact_mod_cast hh
    have hu : (m:ℤ) ≤ ⌊h n⌋ := by omega
    exact (show (m:ℝ) ≤ ⌊h n⌋ by exact_mod_cast hu).trans (Int.floor_le _)
  · intro hm
    have hh : (m:ℤ) ≤ ⌊h n⌋ := Int.le_floor.mpr (by exact_mod_cast hm)
    unfold snap
    exact (show (m:ℝ) ≤ ⌊h n⌋ by exact_mod_cast hh).trans (by linarith)

theorem steady_snap {h : ℕ → ℝ} (hh : Steady h) : Steady (snap h) := by
  have he {a b : ℕ} (ht : h a ≤ h b) : snap h a ≤ snap h b :=
    add_le_add_left (Int.cast_le.mpr (Int.floor_mono ht)) _
  rcases hh with hh|hh
  · exact Or.inl fun _ a _ b t => he (hh a b t)
  · exact Or.inr fun _ a _ b t => he (hh a b t)

open Mesh

theorem exact_mesh (hm : 0 ≤ M) (hj : Segment M J) (hi : 2*M ≤ (2:ℝ)^i)
    (β : ℕ → ℂ) (I : Finset ℕ) (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) :
    domain β I J h g = rectangle β (baseI M I (snap h)) J g +
      ∑ l ∈ range i, layer M β I J (snap h) g l := by
  have he : domain β I J h g = domain β I J (snap h) g := by
    simp only [domain,front,snap_le]
  rw [he,split_domain hm hj β I (snap h) g i]
  suffices hh : fringe M β I J (snap h) g i = 0 by rw [hh,add_zero]
  have hw : M/2^i ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine sum_eq_zero fun j _ => sum_eq_zero fun n hn => mul_eq_zero_of_right _ ?_
  have h1 := (mem_filter.mp hn).2.2
  rw [edge_gap] at h1
  have hu : front (bandJ M J i j) (snap h n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hh => ?_
    have ht := (mem_cell.mp (mem_inter.mp (mem_filter.mp hh).1).2).2.1
    have hl := (snap_le h m n).mp (mem_filter.mp hh).2
    have hf : (m:ℤ) ≤ ⌊h n⌋ := Int.le_floor.mpr (by exact_mod_cast hl)
    unfold snap at h1
    linarith [show (m:ℝ) ≤ ⌊h n⌋ by exact_mod_cast hf]
  rw [hu,sum_empty]

structure Region where
  I : ℕ → Finset ℕ
  J : ℕ → Finset ℕ
  h : ℕ → ℕ → ℝ

structure Region.Ok (u : Region) (M N Q : ℝ) : Prop where
  first : ∀ q ∈ box Q, Segment N (u.I q)
  second : ∀ q ∈ box Q, Segment M (u.J q)
  steady : ∀ q ∈ box Q, Steady (u.h q)

def Region.base (u : Region) (M : ℝ) : Layer Unit :=
  ⟨{()},fun q _ => baseI M (u.I q) (snap (u.h q)),fun q _ => u.J q⟩
def Region.sub (u : Region) (M : ℝ) (i : ℕ) : Layer ℕ :=
  ⟨axis i,fun q => stepI M (u.I q) (snap (u.h q)) i,fun q => stepJ M (u.J q) i⟩

theorem base_ok {u : Region} (hu : u.Ok M N Q) : (u.base M).Ok M N Q := by
  refine ⟨⟨?_,fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim ..⟩,
    ⟨fun q hq _ _ => hu.second q hq,fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim ..⟩⟩
  exact fun q hq _ _ => base_segment (steady_snap (hu.steady q hq)) (hu.first q hq) _

theorem sub_ok {u : Region} (hu : u.Ok M N Q) (hm : 0 ≤ M) (i : ℕ) :
    (u.sub M i).Ok M N Q := by
  refine ⟨⟨fun q hq _ _ => band_segment (steady_snap (hu.steady q hq)) (hu.first q hq) _ _,?_⟩,
    ⟨fun q hq _ _ => bandJ_segment (hu.second q hq) _ _,?_⟩⟩
  · exact fun _ _ _ _ _ _ _ hv hw => rest_unique hm (step_sub hm hv) (step_sub hm hw)
  · intro q _ j _ k _ n hn hn'
    by_contra h
    exact disjoint_left.mp (Tree.disjoint hm (i+1) (show 2*j ≠ 2*k by omega))
      (mem_inter.mp hn).2 (mem_inter.mp hn').2
