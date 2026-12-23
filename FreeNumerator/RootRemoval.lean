module

public import FreeNumerator.Scale
public import FreeNumerator.Determinant

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Numerators Real
variable {ι : Type*} {A X : ℝ} {S : Finset ι} {F G : ι → ℤ}

/-- The root selection theorem with arbitrary polynomial height.
Both the number of roots and the sum over surviving forms have a uniform
subpolynomial loss. An index set allows repeated forms. -/
theorem lemma_5_1 (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X A : ℝ}, 2 ≤ X → 0 ≤ A → 2 * A ≤ X →
    ∀ (S : Finset ι) (F G : ι → ℤ) (u : ℕ → ℤ),
      (∀ i ∈ S, |(F i : ℝ)| ≤ X ^ K ∧ |(G i : ℝ)| ≤ X ^ K) →
    ∃ E : ℕ → Finset ι, (∀ a, Selected S F G (u a) a (E a)) ∧
      (∀ a ∈ box A, ((E a).card : ℝ) ≤ C * X ^ ε) ∧
      ∀ E' : ℕ → Finset ι, (∀ a ∈ box A, Selected S F G (u a) a (E' a)) →
        ∑ a ∈ box A, cost (others S F G (E' a)) F G (u a) a ≤
          C * X ^ ε * A * S.card := by
  let k := K + K + 1
  let δ := ε / k
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  obtain ⟨C,hC,h⟩ := Scale.exists_mul (ε := δ) (by unfold δ; positivity)
  refine ⟨2 * C,by linarith,?_⟩
  intro X A hx ha hax S F G u hf
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hh : X ≤ X ^ k := le_self_pow₀ hx1 (by unfold k; omega)
  have hL : Scale (X ^ k) (C * X ^ ε) := by
    have hh' := h _ (hx.trans hh)
    rw [← Real.rpow_natCast_mul hx0.le, show k * δ = ε from mul_div_cancel₀ _ hk.ne'] at hh'
    exact hh'
  choose E hE using fun a => select S F G (u a) a
  have hτ : ∀ a ∈ box A, (a.divisors.card : ℝ) ≤ C * X ^ ε :=
    fun a h => hL.divisors (((le_box ha h).trans hax).trans hh)
  refine ⟨E,hE,fun a h => (Nat.cast_le.mpr (hE a).2.1).trans
    ((hτ a h).trans (by have := hL.pos; nlinarith)),?_⟩
  intro E' hE'
  have ht (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ((det F G i j).natAbs.divisors.card : ℝ) ≤ C * X ^ ε := by
    apply hL.divisors
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, det, Int.cast_sub,
      Int.cast_mul, Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ X ^ K * X ^ K + X ^ K * X ^ K := by
        gcongr
        · exact (hf i hi).1
        · exact (hf j hj).2
        · exact (hf j hj).1
        · exact (hf i hi).2
      _ ≤ _ := by unfold k; rw [pow_succ,pow_add]; nlinarith [sq_nonneg (X ^ K)]
  exact (determinant S F G u E' (X := 2*A) (fun _ h => ⟨pos_box h,le_box ha h⟩)
    (by positivity) hL.pos.le hE' hτ ht).trans (by apply le_of_eq; ring)
