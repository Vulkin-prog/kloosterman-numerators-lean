module

public import FreeNumerator.Induced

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
variable {V : ℝ}

theorem factor_avg (p : Logs X Z) (hy : Y ≤ 2*X) (hy' : 0 ≤ Y) (hg : 0 < g) :
    ∑ r ∈ upto (Y/g), ((g*r).divisors.card:ℝ) ≤
      Y * Z * ((g.divisors.card:ℝ) / g) := by
  calc
    _ ≤ ∑ r ∈ upto (Y/g), (g.divisors.card:ℝ)*r.divisors.card :=
      sum_le_sum fun r _ => tau_prod g r
    _ ≤ (g.divisors.card:ℝ)*(Y/g * Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (p.mean_tau ((div_le_self hy'
        (by exact_mod_cast hg)).trans hy) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Average the imprimitive part *before* estimating the primitive sums. -/
theorem clear_lifts (p : Logs X Z) (hy : Y ≤ 2*X) (hy' : 0 ≤ Y)
    (hyu : Y ≤ U) (hv : Y ≤ V) (β : ℕ → ℂ) (I : Finset ℕ) (f : ℕ) :
    ∑ s ∈ upto Y, contribut β I f s ≤
      U * Z * ∑ g ∈ upto V, ((g.divisors.card:ℝ)/g)*primitiveSq (sieved β g) I f := by
  have hz := p.pos
  simp only [contribut,mul_sum]
  rw [split_factors hy']
  have hs : upto Y ⊆ upto V := fun _ h => (mem_upto (hy'.trans hv)).mpr ⟨upto_pos h,
    ((mem_upto hy').mp h).2.trans (hv)⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun g _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (prim_nn ..))) ?_
  refine sum_le_sum fun g hg => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((factor_avg p hy hy' (upto_pos hg)).trans
    (by gcongr)) (prim_nn ..)

theorem one_dyad (p : Logs X Z) (hq : 0 ≤ Q) (hx : Q ≤ X)
    (hr : 0 < R) (hn : 1 ≤ 2*N) (β : ℕ → ℂ) :
    ∑ q ∈ box Q, chare (box R) β (box N) q ≤
      (2*Q/R*Z^3*(56*N+16*R^2))*l2 (box N) β^2 := by
  have hz := p.pos
  have hn' : 0 ≤ N := by linarith
  have hq' : 2*Q ≤ 2*X := by gcongr
  have hs : box Q ⊆ upto (2*Q) := fun _ h => (mem_upto (by positivity)).mpr
    ⟨pos_box h,le_box hq h⟩
  have ht : box R ⊆ upto (2*R) := fun _ h => (mem_upto (by positivity)).mpr
    ⟨pos_box h,le_box hr.le h⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => chare_nn ..))
    ((all_lifts (fun _ h => pos_box h) (by positivity) β _).trans ?_)
  have hf (f : ℕ) (h : f ∈ box R) : 2*Q/f ≤ 2*Q ∧ 2*Q/f ≤ 2*Q/R :=
    ⟨div_le_self (by positivity) (by exact_mod_cast pos_box h),
      div_le_div_of_nonneg_left (by positivity) hr ((mem_box hr.le).mp h).1.le⟩
  have h1 (f : ℕ) (h : f ∈ box R) :=
    clear_lifts p ((hf f h).1.trans hq') (by positivity)
      (hf f h).2 (hf f h).1 β (box N) f
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum,sum_comm]
  have h2 (g : ℕ) :
      ∑ f ∈ box R, ((g.divisors.card:ℝ)/g)*primitiveSq (sieved β g) (box N) f ≤
        ((g.divisors.card:ℝ)/g)*((56*N+16*R^2)*l2 (box N) β^2) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((weaker ht hr.le hn _).trans
      (mul_le_mul_of_nonneg_left (sieved_l2 ..) (by positivity))) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => h2 g) (by positivity)).trans ?_
  rw [← sum_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (p.weighted_tau hq' (by positivity)) (by positivity)) (by positivity)) (le_of_eq (by ring))
