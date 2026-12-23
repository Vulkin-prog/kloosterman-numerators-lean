module

public import FreeNumerator.PureTesting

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


def evaluated (M : ℝ) (q : ℕ) (I : Finset ℕ) (β α : ℕ → ℂ) :=
  rectangle β I (whole M q) (fun m n => α m * delta q 1 (m*n))

/-- The converse uses only class one, rational frequencies, and the
leftmost complete periods inside the m interval. -/
def Probes (M N Q₀ : ℝ) (β : ℕ → ℂ) (B : ℝ) :=
  ∀ q ∈ upto Q₀, ∀ I : Finset ℕ, Segment N I →
    ∀ k ∈ range q, ‖evaluated M q I β (ray q k)‖ ≤ B

theorem PureBound.probes (h : PureBound M N Q₀ β B) (hm : 1 ≤ M) (hq : 1 ≤ Q₀) :
    Probes M N Q₀ β B := by
  intro q hq' I hi k _
  have hp := upto_pos hq'
  have hu := whole_ok (zero_le_one.trans hm) hp
  let u : Region := ⟨fun _ => I,fun _ => whole M q,fun _ _ => 2*M⟩
  let z := pure β (fun _ => 1) (fun _ => (k:ℝ)/q)
  have he : Csum z u 1 q = evaluated M q I β (ray q k) := by
    simp only [Csum,z,u,pure,principal hp (Nat.coprime_one_left _)]
    exact domain_rectangle (zero_le_one.trans hm) hu _ _ _
  rw [← he]
  exact (cumulative_test hq (fun q' => ‖Csum z u 1 q'‖) (fun _ => norm_nonneg _) hq').trans
    (h _ _ u (fun _ _ => Nat.coprime_one_left _) (fun _ _ => hi)
      (fun _ _ => hu) (fun _ _ => steady_constant _))

theorem eval_whole [NeZero q] (hχ : χ ≠ 1) (β : ℕ → ℂ) (I : Finset ℕ) (M : ℝ) :
    evaluated M q I β (fun m => conj (χ m)) = periods M q * twistI β I χ := by
  have he (n : ℕ) : ∑ m ∈ whole M q, conj (χ m) * delta q 1 (m*n) = periods M q * χ n := by
    have hh := period_sum (⌊M⌋₊+1) (periods M q)
      (fun x : ZMod q => conj (χ x) * Drow q 1 n x)
    simp_rw [Drow_nat (Nat.coprime_one_left _),extract_period hχ] at hh
    exact hh
  simp only [evaluated,rectangle,he,twistI,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_inverse [NeZero q] (g : ZMod q → ℂ) (β : ℕ → ℂ)
    (I : Finset ℕ) (M : ℝ) :
    evaluated M q I β (fun m => conj (g m)) =
      ∑ k ∈ range q, coeff q g k * evaluated M q I β (ray q k) := by
  simp only [evaluated,rectangle,recover g,sum_mul,mul_sum,ray]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := range q)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Probes.extract (h : Probes M N Q₀ β B) (hb : 0 ≤ B)
    (hq : q ∈ upto Q₀) (hχ : χ ≠ 1) (hi : Segment N I) :
    (periods M q:ℝ)*‖twistI β I χ‖ ≤ √(q:ℝ)*B := by
  let : NeZero q := ⟨(upto_pos hq).ne'⟩
  rw [← Complex.norm_natCast (periods M q),← norm_mul,← eval_whole hχ,eval_inverse]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_l1 (fun x => χ x) χ.norm_le_one) hb)
  rw [sum_mul]
  exact sum_le_sum fun k hk => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h q hq I hi k hk) (norm_nonneg _)

theorem Probes.character (h : Probes M N Q₀ β B) (hb : 0 ≤ B)
    (hq : q ∈ upto Q₀) (hm : 2*q ≤ M) (hχ : χ ≠ 1) (hi : Segment N I) :
    M*‖twistI β I χ‖ ≤ 2*q*√(q:ℝ)*B := by
  refine (mul_le_mul_of_nonneg_right (periods_many (upto_pos hq) hm) (norm_nonneg _)).trans ?_
  have he := mul_le_mul_of_nonneg_left (h.extract hb hq hχ hi) (by positivity : 0 ≤ 2*(q:ℝ))
  linarith
