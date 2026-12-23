module

public import FreeNumerator.Selection

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Numerators Real
variable {ι : Type*} (S : Finset ι) (F G : ι → ℤ)
variable {X L : ℝ} {a d : ℕ} {x : ℤ}

def cost (x : ℤ) (a : ℕ) :=
  ∑ i ∈ S, √(ng a (F i * x + G i))

lemma cost_bound (ha : 0 < a) :
    cost S F G x a ≤
    ∑ d ∈ a.divisors, √(d : ℝ) * (hits S F G x d).card := by
  simp only [hits, ← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  let j := F i * x + G i
  have hh := single_le_sum (f := fun d : ℕ => √(d : ℝ) * (if (d : ℤ) ∣ j then (1:ℝ) else 0))
    (fun d hd => by split <;> positivity) (ng_mem ha j)
  simpa only [ite_eq_left (ng_dvd a j),mul_one] using hh

def pairs (a : ℕ) :=
  ∑ d ∈ a.divisors, (d : ℝ) * ∑ i ∈ S, ∑ j ∈ S, trials F G d i j

lemma pairs_nn (a : ℕ) : 0 ≤ pairs S F G a :=
  sum_nonneg fun d _ => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => trials_nn ..)

lemma cost_square {E : Finset ι} (ha : 0 < a) (hE : Selected S F G x a E) :
    cost (others S F G E) F G x a ^ 2 ≤ (a.divisors.card : ℝ) * pairs S F G a := by
  let T := others S F G E
  refine (pow_le_pow_left₀ (by unfold cost; positivity)
    (cost_bound T F G (x := x) ha) 2).trans (sum_sq_bound.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun d hd => ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (hit_sq S F G hE hd) (by positivity)

theorem pairs_sum {s : Finset ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ (a : ℝ) ≤ X) (hx : 0 ≤ X) (hL : 0 ≤ L)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ((det F G i j).natAbs.divisors.card : ℝ) ≤ L) :
    ∑ a ∈ s, pairs S F G a ≤ (S.card : ℝ) ^ 2 * (L * X) := by
  have he (a : ℕ) :
      pairs S F G a = ∑ i ∈ S, ∑ j ∈ S, ∑ d ∈ a.divisors, (d : ℝ) * trials F G d i j := by
    simp only [pairs, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp_rw [he]
  rw [sum_comm, sq, mul_assoc]
  refine sum_pos_bound fun i hi => ?_
  rw [sum_comm]
  refine sum_pos_bound fun j hj => ?_
  by_cases hn : det F G i j = 0
  · simp [trials,hn,mul_nonneg hL hx]
  simpa only [trials, hn, ne_eq, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero] using
    (sum_dvd_weight hs hx hn).trans (mul_le_mul_of_nonneg_right (ht i hi j hj) hx)

/-- Finite form of Lemma 5.1, with explicit loss and no dyadic lower bound.
Each root is selected before any restriction using the second modulus. -/
theorem determinant {s : Finset ℕ} (u : ℕ → ℤ) (E : ℕ → Finset ι)
    (hs : ∀ a ∈ s, 0 < a ∧ (a : ℝ) ≤ X) (hx : 0 ≤ X) (hL : 0 ≤ L)
    (hE : ∀ a ∈ s, Selected S F G (u a) a (E a))
    (ha : ∀ a ∈ s, (a.divisors.card : ℝ) ≤ L)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ((det F G i j).natAbs.divisors.card : ℝ) ≤ L) :
    ∑ a ∈ s, cost (others S F G (E a)) F G (u a) a ≤ X * L * S.card := by
  have hc : (s.card : ℝ) ≤ X := by
    simpa using multiples_bound hs hx (d := 1) (by decide)
  have hc' : ∑ a ∈ s, (a.divisors.card : ℝ) ≤ X * L :=
    (sum_pos_bound ha).trans (by gcongr)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ a ∈ s, (a.divisors.card : ℝ)) * ∑ a ∈ s, pairs S F G a :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun a _ => by positivity)
        (fun a _ => pairs_nn ..) fun a h => cost_square S F G (hs a h).1 (hE a h)
    _ ≤ X * L * ((S.card : ℝ) ^ 2 * (L * X)) :=
      mul_le_mul hc' (pairs_sum S F G hs hx hL ht)
        (sum_nonneg fun _ _ => pairs_nn ..) (by positivity)
    _ = _ := by ring
