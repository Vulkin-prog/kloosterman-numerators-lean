module

public import FreeNumerator.Maximum

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real

/-- Maximum for a free numerator and an arbitrary subinterval. By the real
supremum convention an empty family has value zero. -/
def largeMax (β : ℕ → ℂ) (N D : ℝ) (q : ℕ) :=
  sSup {x : ℝ | ∃ b : ℕ, b < q ∧ D ≤ (denom q b:ℝ) ∧
    ∃ I, Segment N I ∧ x = ‖Ksum β q b I‖}

/-- The public supremum agrees with the finite maximizing choice used in the proof. -/
theorem largeMax_eq (β : ℕ → ℂ) (N D : ℝ) (q : ℕ) :
    largeMax β N D q = freeMax β N D q := by
  let S := {x : ℝ | ∃ b : ℕ, b < q ∧ D ≤ (denom q b:ℝ) ∧
    ∃ I, Segment N I ∧ x = ‖Ksum β q b I‖}
  have hub : ∀ x ∈ S, x ≤ freeMax β N D q := by
    rintro x ⟨b,hb,hd,I,hi,rfl⟩
    exact Maximum.bound (p := fun b => D ≤ (denom q b:ℝ)) β hb hd hi
  refine le_antisymm (Real.sSup_le hub (Maximum.nonneg ..)) ?_
  rcases Maximum.cases β N q (fun b => D ≤ (denom q b:ℝ)) with h|h
  · rw [freeMax,h]
    exact Real.sSup_nonneg (by rintro x ⟨b,_,_,I,_,rfl⟩; exact norm_nonneg _)
  · exact le_csSup (s := S) ⟨_,hub⟩ h
