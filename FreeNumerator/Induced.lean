module

public import FreeNumerator.Multiplicative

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


def sieved (β : ℕ → ℂ) (g n : ℕ) := if g ∣ n then β n else 0

lemma sieved_l2 (β : ℕ → ℂ) (g : ℕ) (I : Finset ℕ) :
    l2 I (sieved β g)^2 ≤ l2 I β^2 := by
  rw [l2_sq,l2_sq]
  refine sum_le_sum fun n _ => ?_
  unfold sieved
  split
  · exact le_rfl
  · simp

theorem lift_part (hf : f ∣ q) (ψ : DC f) (β : ℕ → ℂ) (I : Finset ℕ) :
    twistI β I (changeLevel hf ψ) = ∑ n ∈ I with n.Coprime (q/f), β n * ψ n := by
  rw [lift_sum,sum_filter,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have he : n.Coprime q ↔ n.Coprime f ∧ n.Coprime (q/f) := by
    rw [← Nat.coprime_mul_iff_right,Nat.mul_div_cancel' hf]
  by_cases hn : n.Coprime f
  · have hu : n.Coprime q ↔ n.Coprime (q/f) := he.trans (and_iff_right hn)
    simp only [hu]
  · have hh : ψ n = 0 := ψ.map_nonunit (fun h => hn ((isUnit_iff_coprime ..).mp h))
    simp [hh]

theorem lift_sq (hq : 0 < q) (hf : f ∣ q) (ψ : DC f) (β : ℕ → ℂ) (I : Finset ℕ) :
    ‖twistI β I (changeLevel hf ψ)‖^2 ≤
      ((q/f).divisors.card:ℝ) * ∑ g ∈ (q/f).divisors, ‖twistI (sieved β g) I ψ‖^2 := by
  rw [lift_part,sieve_identity (Nat.div_pos (Nat.le_of_dvd hq hf)
    (Nat.pos_of_dvd_of_pos hf hq))]
  refine (sq_sum ..).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro g _
  have he : ∑ n ∈ I with g ∣ n, β n * ψ n = twistI (sieved β g) I ψ := by
    simp only [twistI,sieved,ite_mul,zero_mul,sum_filter]
  rw [he,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (mu_bound g)) 2

def contribut (β : ℕ → ℂ) (I : Finset ℕ) (f s : ℕ) :=
  (s.divisors.card:ℝ) * ∑ g ∈ s.divisors, primitiveSq (sieved β g) I f

theorem packet (hq : 0 < q) (hf : f ∣ q) (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ χ : DC q with χ.conductor = f, ‖twistI β I χ‖^2 ≤ contribut β I f (q/f) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [sum_conductor hf]
  refine (sum_le_sum (fun ψ _ => lift_sq hq hf ψ β I)).trans ?_
  rw [← mul_sum,sum_comm]
  exact le_rfl

theorem all_lifts {T : Finset ℕ} (ht : ∀ f ∈ T, 0 < f) (hy : 0 ≤ Y)
    (β : ℕ → ℂ) (I : Finset ℕ) :
    ∑ q ∈ upto Y, chare T β I q ≤
      ∑ f ∈ T, ∑ s ∈ upto (Y/f), contribut β I f s := by
  simp only [chare,charges,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun f hf => ?_
  rw [← sum_filter]
  simp_rw [← sum_filter]
  refine (sum_le_sum (s := (upto Y).filter (f ∣ ·)) (fun _ hq => packet (f := f) (upto_pos (mem_filter.mp hq).1)
    (mem_filter.mp hq).2 β I)).trans ?_
  rw [sum_upto_mul hy (ht _ hf)]
  simp [Nat.mul_div_cancel_left _ (ht _ hf)]
