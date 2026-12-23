module

public import FreeNumerator.WeightData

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


/-- A finite interval Siegel–Walfisz condition at level H with relative error t. -/
def SW (Y H t : ℝ) (α : ℕ → ℂ) :=
  ∀ (f : ℕ), 0 < f → (f:ℝ) ≤ H → ∀ ψ : DC f, ψ ≠ 1 →
    ∀ I : Finset ℕ, Segment Y I → ‖twistI α I ψ‖ ≤ t*Y

/-- Möbius inversion with respect to the level works even when g is
not squarefree. The factor μ(g) is included in the identity. -/
theorem invert_multiples (hg : 0 < g) (I : Finset ℕ) (b : ℕ → ℂ) :
    (ArithmeticFunction.moebius g:ℂ) * ∑ n ∈ I with g ∣ n, b n =
      ∑ e ∈ g.divisors, (ArithmeticFunction.moebius (g/e):ℂ) *
        ∑ n ∈ I with n.Coprime e, b n := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun d e =>
    (ArithmeticFunction.moebius d:ℂ) * ∑ n ∈ I with n.Coprime e, b n)]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun g => (ArithmeticFunction.moebius g:ℂ) * ∑ n ∈ I with g ∣ n, b n)
    (g := fun e => ∑ n ∈ I with n.Coprime e, b n)).mp
      (fun _ he => (sieve_identity he I b).symm) g hg
  exact hinv.symm

theorem small_multiple (hy : 0 ≤ Y) (ht : 0 ≤ t) (h : SW Y (F*U) t α)
    (hi : Segment Y I) (hf : 0 < f) (hf' : (f:ℝ) ≤ F) (hψ : ψ ≠ 1)
    (hg : 0 < g) (hg' : (g:ℝ) ≤ U) :
    ‖(ArithmeticFunction.moebius g:ℂ) * ∑ n ∈ I with g ∣ n, α n * ψ n‖ ≤ U * (t*Y) := by
  rw [invert_multiples hg]
  have hu : (g.divisors.card:ℝ) ≤ U := by
    refine le_trans (Nat.cast_le.mpr <| card_le_card (divisor_subset_upto
      (by positivity : 0 ≤ (g:ℝ)) le_rfl)) ((upto_card (by positivity)).trans hg')
  refine (norm_sum_le ..).trans ((sum_pos_bound ?_).trans
    (mul_le_mul_of_nonneg_right hu (by positivity)))
  intro e he
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans ?_
  have hp := Nat.pos_of_mem_divisors he
  let : NeZero (f*e) := ⟨(Nat.mul_pos hf hp).ne'⟩
  have hh : (e:ℝ) ≤ U := (Nat.cast_le.mpr <| Nat.le_of_dvd hg
    (Nat.dvd_of_mem_divisors he)).trans hg'
  have hb : ((f*e:ℕ):ℝ) ≤ F*U := by
    rw [Nat.cast_mul]; exact mul_le_mul hf' hh (by positivity) ((Nat.cast_nonneg _).trans hf')
  have hc := h (f*e) (by positivity) hb (changeLevel (dvd_mul_right f e) ψ)
    (fun h => hψ ((changeLevel_eq_one_iff _).mp h)) I hi
  rw [lift_part,Nat.mul_div_cancel_left _ hf] at hc
  exact hc

theorem large_multiple (hy : 0 ≤ Y) (ha : l2 (box Y) α ≤ √Y)
    (hi : Segment Y I) (hu : 0 < U) (hg : U < (g:ℝ)) (ψ : DC f) :
    ‖(ArithmeticFunction.moebius g:ℂ) * ∑ n ∈ I with g ∣ n, α n * ψ n‖ ≤ 2*Y/√U := by
  let S := I.filter (g ∣ ·)
  have hs : S ⊆ box Y := (filter_subset ..).trans hi.sub
  have hg' : 0 < g := Nat.cast_pos.mp (hu.trans hg)
  have hh : U * (S.card:ℝ) ≤ 2*Y :=
    (mul_le_mul_of_nonneg_right hg.le (by positivity)).trans
      (multiples_bound (fun _ hi' => ⟨pos_box (hi.sub hi'),le_box hy (hi.sub hi')⟩)
        (by positivity) hg')
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans
    ((norm_sum_le ..).trans ?_)
  refine (sum_le_sum (g := fun n => ‖α n‖) fun n _ => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
  refine (l2_l1 _ _).trans ((mul_le_mul_of_nonneg_left ((l2_sub hs α).trans ha)
    (sqrt_nonneg _)).trans ?_)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hy,div_pow,sq_sqrt hu.le,
    le_div_iff₀ hu]
  nlinarith [mul_le_mul_of_nonneg_right hh hy]

def loss (U t : ℝ) := U*t + 2/√U

theorem induced_small (hy : 0 ≤ Y) (ht : 0 ≤ t) (h : SW Y (F*U) t α)
    (hi : Segment Y I) (ha : l2 (box Y) α ≤ √Y) (hu : 0 < U)
    (hq : 0 < q) (hc : 1 < χ.conductor) (hf : (χ.conductor:ℝ) ≤ F) :
    ‖twistI α I χ‖ ≤ (q.divisors.card:ℝ) * (loss U t * Y) := by
  let : NeZero q := ⟨hq.ne'⟩
  let ψ := χ.primitiveCharacter
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hψ : ψ ≠ 1 := by
    intro he
    have hh := χ.changeLevel_primitiveCharacter
    change changeLevel _ ψ = _ at hh
    rw [he,map_one] at hh
    exact hc.ne (eq_one_iff_conductor_eq_one.mp hh.symm).symm
  have he : twistI α I χ =
      ∑ n ∈ I with n.Coprime q, α n * ψ n := by
    rw [← lift_sum χ.conductor_dvd_level ψ]
    unfold ψ
    rw [χ.changeLevel_primitiveCharacter]
  rw [he,sieve_identity hq]
  refine (norm_sum_le ..).trans (sum_pos_bound ?_)
  intro g hg
  rw [loss,add_mul]
  rcases le_or_gt (g:ℝ) U with hg'|hg'
  · refine (small_multiple hy ht h hi hp hf hψ (Nat.pos_of_mem_divisors hg) hg').trans ?_
    rw [← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · refine (large_multiple hy ha hi hu hg' ψ).trans ?_
    rw [div_mul_eq_mul_div]
    exact le_add_of_nonneg_left (by positivity)
