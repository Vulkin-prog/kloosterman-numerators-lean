module

public import FreeNumerator.SharpPeriod

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}



theorem character_lower (hp : q.Prime) (hχ : χ ≠ 1) (hm : 2*q ≤ M) (hn : 2*q ≤ N)
    (ha : 1 ≤ F) (hb : F < q) :
    M*N ≤ 8*q*‖Csum (repeated χ) (testBox M N q) F q‖ := by
  have hq := hp.pos
  have hm' : 0 ≤ M := by linarith
  have hn' : 0 ≤ N := by linarith
  rw [exact_sharp hp hχ hm' ha hb,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast]
  have hφ : (q:ℝ) ≤ 2*q.totient := by
    exact_mod_cast (show q ≤ 2*q.totient by have := hp.two_le; rw [Nat.totient_prime hp]; omega)
  calc
    _ ≤ (2*(periods M q:ℝ)*q)*(2*(periods N q:ℝ)*q) :=
      mul_le_mul (periods_many hq hm) (periods_many hq hn) hn' (by positivity)
    _ = 4*q*(periods M q:ℝ)*periods N q*q := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hφ
      (by positivity : 0 ≤ 4*q*(periods M q:ℝ)*periods N q)).trans_eq (by ring)

lemma mean_term (hp : 0 < q) (f : ℕ → ℝ) (hf : 0 ≤ f q) :
    √((q:ℝ)/2)*f q ≤ measureQ ((q:ℝ)/2) f := by
  have hp' : (0:ℝ) < q := by positivity
  have h : q ∈ box ((q:ℝ)/2) := (mem_box (by positivity)).mpr ⟨by linarith,by linarith⟩
  rw [measureQ,sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_sq hf).symm.le.trans
    (sqrt_le_sqrt (single_le_sum (f := fun i => f i ^ 2) (fun _ _ => sq_nonneg _) h)))
      (sqrt_nonneg _)

/-- Finite lower bound on the actual quadratic mean in the theorem.
The same example works without equality of the two lengths. -/
theorem sharp_mean (hp : q.Prime) (hχ : χ ≠ 1) (hm : 2*q ≤ M) (hn : 2*q ≤ N) :
    M*N/(16*√((q:ℝ)/2)) ≤ measureQ ((q:ℝ)/2)
      (fun r => ‖Csum (repeated χ) (testBox M N q) ((q:ℝ)/2) r‖) := by
  have hq := hp.pos
  have ha : 1 ≤ (q:ℝ)/2 := by linarith [show (2:ℝ) ≤ q by exact_mod_cast hp.two_le]
  have hb : (q:ℝ)/2 < q := by linarith
  refine le_trans ?_ (mean_term hq _ (norm_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  exact (character_lower hp hχ hm hn ha hb).trans_eq (by
    rw [show ∀ x : ℝ, √((q:ℝ)/2)*x*(16*√((q:ℝ)/2)) = 8*q*x from fun x => by
      calc
        _ = 16*√((q:ℝ)/2)^2*x := by ring
        _ = _ := by rw [sq_sqrt (by positivity)]; ring])

theorem sharp_price (hp : q.Prime) (hχ : χ ≠ 1) (hm : 2*q ≤ M) (hn : 2*q ≤ N)
    (hu : (q:ℝ) ≤ Q₀) :
    M*N/(16*√((q:ℝ)/2)) ≤ cost (repeated χ) (testBox M N q) Q₀ ((q:ℝ)/2) := by
  have hq : 1 ≤ (q:ℝ)/2 := by linarith [show (2:ℝ) ≤ q by exact_mod_cast hp.two_le]
  refine (sharp_mean hp hχ hm hn).trans ?_
  rw [cost,cumulative]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => norm_nonneg _)
    (le_csSup (bounded_means (by linarith : 1 ≤ Q₀) _) ⟨_,⟨hq,by linarith⟩,rfl⟩)
