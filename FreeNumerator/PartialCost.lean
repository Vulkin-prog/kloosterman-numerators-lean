module

public import FreeNumerator.Partial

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


def stepTrial (M : ℝ) (w : Trial) (h : ℕ → ℝ) (i j : ℕ) : Trial :=
  ⟨w.c,w.ξ,stepI M w.I h i j,stepJ M w.J i j⟩
def restTrial (M : ℝ) (w : Trial) (h : ℕ → ℝ) (i j : ℕ) : Trial :=
  ⟨w.c,0,restI M w.I h i j,bandJ M w.J i j⟩
def baseTrial (M : ℝ) (w : Trial) (h : ℕ → ℝ) : Trial :=
  { w with I := baseI M w.I h }

structure Good (M N Q : ℝ) (z : ℕ → Trial) (hs : ℕ → ℕ → ℝ) : Prop where
  ok : ∀ q ∈ box Q, (z q).Ok M N q
  steady : ∀ q ∈ box Q, Steady (hs q)

lemma rest_size (hm : 0 ≤ M) (hi : (2:ℝ)^i ≤ M) (J : Finset ℕ) (j : ℕ) :
    ((bandJ M J i j).card:ℝ) ≤ 2*(M/2^i) :=
  (Nat.cast_le.mpr <| card_le_card (inter_subset_right ..)).trans (short_card hm hi j)

theorem rest_pieces (hg : Good M N Q z hs) (hm : 0 ≤ M) (hi : (2:ℝ)^i ≤ M) :
    Pieces Q M N (2^i) (axis i) (fun q => restTrial M (z q) (hs q) i) :=
  ⟨⟨fun q hq _ _ => band_segment (hg.steady q hq) (hg.ok q hq).first ..,
      fun _ _ _ _ _ _ _ ha hb => rest_unique hm ha hb⟩,
    fun q hq _ _ => (hg.ok q hq).cop,
    fun q hq _ _ => bandJ_segment (hg.ok q hq).second ..,
    fun _ _ _ _ => rest_size hm hi ..⟩

theorem step_pieces (hg : Good M N Q z hs) (hm : 0 ≤ M) (hi : (2:ℝ)^i ≤ M) :
    Pieces Q M N (2^i) (axis i) (fun q => stepTrial M (z q) (hs q) i) := by
  refine ⟨⟨fun q hq _ _ => band_segment (hg.steady q hq) (hg.ok q hq).first ..,
      fun _ _ _ _ _ _ _ ha hb => rest_unique hm (step_sub hm ha) (step_sub hm hb)⟩,
    fun q hq _ _ => (hg.ok q hq).cop,
    fun q hq _ _ => bandJ_segment (hg.ok q hq).second ..,?_⟩
  intro q _ j _
  refine (Nat.cast_le.mpr <| card_le_card ?_).trans (rest_size hm hi (z q).J j)
  unfold stepTrial stepJ bandJ
  dsimp only
  rw [split_cell hm i j]
  exact inter_subset_inter (Subset.refl _) subset_union_left

theorem rest_mass (hm : 0 ≤ M) (hn : 0 ≤ N) (hi : Segment N I) (hb : l2 (box N) β ≤ √N)
    (h : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ axis i, ∑ n ∈ restI M I h i j, ‖β n‖ ≤ 2*N := by
  have he (j : ℕ) : ∑ n ∈ restI M I h i j, ‖β n‖ =
      ∑ n ∈ box N, if n ∈ restI M I h i j then ‖β n‖ else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show restI M I h i j ⊆ box N from (filter_subset ..).trans hi.sub)]
  simp_rw [he]; rw [sum_comm]
  refine le_trans (sum_le_sum (s := box N) ?_) (l1_le hn hb)
  intro n _
  have hh : ((axis i).filter (fun j => n ∈ restI M I h i j)).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => rest_unique hm (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hh)

def tailMass (M D : ℝ) (β : ℕ → ℂ) (w : Trial) (h : ℕ → ℝ) (q i : ℕ) :=
  ∑ j ∈ axis i, ‖response M D (magnitude β) (restTrial M w h i j) q‖

theorem fringe_cost (hL : Scale X L) (hp : 0 < Q) (hx : 2*Q ≤ X) (hq : q ∈ box Q)
    (hm : 0 < M) (hn : 0 ≤ N) (hD : 1 ≤ D) (hw : 2*D^2*√D < M)
    (hi : (2:ℝ)^i ≤ M) (hz : w.Ok M N q) (hb : l2 (box N) β ≤ √N) (h : ℕ → ℝ) :
    ‖fringe M β w.I w.J h (residual M D w.ξ q w.c) i‖ ≤
      tailMass M D β w h q i + 16 * L * (M*N) / (Q * 2^i) := by
  have hl := hL.pos; have hd := zero_lt_one.trans_le hD
  have he (j : ℕ) (_ : j ∈ axis i) :
      ‖piece M β w.I w.J h (residual M D w.ξ q w.c) i j‖ ≤
      ‖response M D (magnitude β) (restTrial M w h i j) q‖ +
      2*(M/2^i)*(4*(L/Q))*∑ n ∈ restI M w.I h i j, ‖β n‖ := by
    rw [piece,response,restTrial]
    have heq : residual M D 0 q w.c = fun m n => delta q w.c (m*n) :=
      funext fun _ => funext fun _ => residual_zero (pos_box hq) hm hD hw ..
    simp only [heq]
    refine le_trans (domain_majorant (residual_majorant hL hp hx hq hm hd hw w.ξ w.c) β
      (restI M w.I h i j) (bandJ M w.J i j) h) ?_
    gcongr; exact rest_size hm.le hi ..
  refine (norm_sum_le ..).trans ((sum_le_sum he).trans ?_)
  rw [sum_add_distrib,← mul_sum,tailMass]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (rest_mass hm.le hn hz.first hb h i)
    (by positivity)).trans ?_)
  exact le_of_eq (by field_simp; ring)
