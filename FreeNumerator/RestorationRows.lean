module

public import FreeNumerator.TwistSmall
public import FreeNumerator.RestorationMean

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


def reverseI (I : Finset ℕ) (h : ℕ → ℝ) (m : ℕ) := I.filter fun n => (m:ℝ) ≤ h n

lemma reverse_ok (hi : Segment N I) {h : ℕ → ℝ} (hh : Steady h) (m : ℕ) :
    Segment N (reverseI I h m) :=
  Segment.by_height (P := fun x => (m:ℝ) ≤ x) hh hi
    (fun _ _ _ a _ h _ => a.trans h)

def rowTwist (α β : ℕ → ℂ) (I : Finset ℕ) (J : ℕ → Finset ℕ) (χ : DC q) :=
  ∑ n ∈ I, β n * χ n * twistI α (J n) χ

def pairTwist (z : Data) (u : Region) (χ : DC q) :=
  rowTwist (z.α q) z.β (u.I q) (fun n => front (u.J q) (u.h q n)) χ

theorem flip (z : Data) (u : Region) (χ : DC q) :
    pairTwist z u χ = rowTwist z.β (z.α q) (u.J q) (reverseI (u.I q) (u.h q)) χ := by
  simp only [pairTwist,rowTwist,twistI,front,reverseI,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring

lemma loss_nn (hu : 0 < U) (ht : 0 ≤ t) : 0 ≤ loss U t := by unfold loss; positivity

theorem row_small (hm : 0 ≤ M) (hn : 0 ≤ N) (ha : l2 (box M) α ≤ √M)
    (hb : l2 (box N) β ≤ √N) (ht : 0 ≤ t) (hu : 0 < U)
    (hs : SW M (F*U) t α) (hi : Segment N I)
    {J : ℕ → Finset ℕ} (hj : ∀ n, Segment M (J n))
    (hq : 0 < q) (hc : 1 < χ.conductor) (hf : (χ.conductor:ℝ) ≤ F) :
    ‖rowTwist α β I J χ‖ ≤ (q.divisors.card:ℝ)*(2*loss U t*(M*N)) := by
  have he := mass_l1 hn hi.sub hb
  have hl := loss_nn hu ht
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (q.divisors.card:ℝ)*(loss U t*M))).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _))
    (induced_small hm ht hs (hj n) ha hu hq hc hf) (norm_nonneg _) (norm_nonneg _)

theorem pair_small (hm : 0 ≤ M) (hn : 0 ≤ N) (ha : l2 (box M) (z.α q) ≤ √M)
    (hb : l2 (box N) z.β ≤ √N) (ht : 0 ≤ t) (hu : 0 < U)
    (hs : SW N (F*U) t z.β ∨ SW M (F*U) t (z.α q)) (hi : Segment N (u.I q))
    (hj : Segment M (u.J q)) (hh : Steady (u.h q))
    (hq : 0 < q) (hc : 1 < χ.conductor) (hf : (χ.conductor:ℝ) ≤ F) :
    ‖pairTwist z u χ‖ ≤ (q.divisors.card:ℝ)*(2*loss U t*(M*N)) := by
  rcases hs with hs|hs
  · rw [flip,mul_comm M]
    exact row_small hn hm hb ha ht hu hs hj (reverse_ok hi hh) hq hc hf
  · exact row_small hm hn ha hb ht hu hs hi (fun _ => hj.front _) hq hc hf
