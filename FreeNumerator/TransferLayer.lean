module

public import FreeNumerator.TransferInputs
public import FreeNumerator.IntervalsLift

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


structure Data where
  α : ℕ → ℕ → ℂ
  β : ℕ → ℂ
  c : ℕ → ℕ

structure Data.Ok (z : Data) (M N Q : ℝ) : Prop where
  cop : ∀ q ∈ box Q, (z.c q).Coprime q
  first : l2 (box N) z.β ≤ √N
  second : ∀ q ∈ box Q, l2 (box M) (z.α q) ≤ √M

/-- The two families of projections at one depth are separately disjoint. -/
structure Layer (ι : Type*) where
  ids : Finset ι
  I : ℕ → ι → Finset ℕ
  J : ℕ → ι → Finset ℕ

structure Layer.Ok (b : Layer ι) (M N Q : ℝ) : Prop where
  first : Separate N (box Q) b.ids b.I
  second : Separate M (box Q) b.ids b.J

theorem mass {s : Finset ι} {J : ℕ → ι → Finset ℕ} (h : Separate M (box Q) s J)
    (hq : q ∈ box Q) (hm : 0 ≤ M) (ha : l2 (box M) α ≤ √M) :
    ∑ i ∈ s, l2 (J q i) α ^ 2 ≤ M := by
  have hp := pow_le_pow_left₀ (l2_nn ..) ha 2
  rw [sq_sqrt hm,l2_sq] at hp
  have hh : Set.PairwiseDisjoint (↑s : Set ι) (J q) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ hn hn' => hij (h.uniq q hq i hi j hj _ hn hn')
  simp_rw [l2_sq,← sum_biUnion hh]
  exact (sum_le_sum_of_subset_of_nonneg
    (biUnion_subset.mpr fun i hi => (h.interval q hq i hi).sub)
    (fun _ _ _ => sq_nonneg _)).trans hp

def Layer.energyA (b : Layer ι) (z : Data) (V : ℕ → Finset ℕ) (q : ℕ) :=
  ∑ i ∈ b.ids, ∑ k ∈ V q, ‖Ahat (z.α q) (b.J q i) q k‖^2

def Layer.energyB (b : Layer ι) (z : Data) (V : ℕ → Finset ℕ) (S : Finset ℕ) (q : ℕ) :=
  ∑ i ∈ b.ids, ∑ k ∈ V q,
    ‖project (pool S q) (Bhat z.β (b.I q i) (z.c q)) k‖^2

def Layer.part (b : Layer ι) (z : Data) (V : ℕ → Finset ℕ) (S : Finset ℕ) (q : ℕ) :=
  (q:ℂ)⁻¹ * ∑ i ∈ b.ids,
    cellCost q (z.c q) (z.α q) z.β (b.I q i) (b.J q i) (V q) S

theorem Layer.bound (b : Layer ι) (z : Data) (V : ℕ → Finset ℕ) (S : Finset ℕ)
    (hq : 0 < Q) (ha : ∀ q ∈ box Q, b.energyA z V q ≤ A)
    (hb : ∑ q ∈ box Q, b.energyB z V S q ≤ Q * B) (ha' : 0 ≤ A) :
    rms Q (b.part z V S)^2 ≤ A * B := by
  rw [rms_sq hq.le]
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [← mul_assoc,← sq,mul_sum,mul_left_comm Q A]
  refine le_trans (sum_le_sum (g := fun q => A*b.energyB z V S q) ?_) (by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb ha')
  intro q h
  have hp := pos_box h
  have hh : 0 ≤ b.energyB z V S q := by unfold Layer.energyB; positivity
  refine le_trans (b := b.energyA z V q * b.energyB z V S q) ?_ (mul_le_mul_of_nonneg_right (ha _ h) hh)
  rw [part,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← mul_assoc,← mul_pow]
  have hu : Q*(q:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact ((mem_box hq.le).mp h).1.le
  refine le_trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hu)) ?_
  unfold Layer.energyA Layer.energyB cellCost
  rw [← sum_product',← sum_product',← sum_product']
  exact cauchy_sum ..
