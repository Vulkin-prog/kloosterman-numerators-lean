module

public import FreeNumerator.Row

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Lin Kl Real
namespace Row

variable {a : ℕ} {S : Finset Tr} {H X L A B : ℝ} {r : Row a} {z : List4}

theorem completion (ha : 0 < a) (h : r.Valid S H) (hz : z ∈ quads S)
    (ht : ∀ t ∈ parts z, r.allow t) (hB : 0 ≤ B) :
    ‖r.bsum B z‖ ≤ (r.u * V z).divisors.card * (coeff a (J r.k z) *
      (r.w * (1 + Real.log a) + 2 * B / (a:ℝ))) := by
  let : NeZero a := ⟨ha.ne'⟩
  let T := List4.domain B r.N r.w r.p r.d z
  have hh := mem_all.mp hz
  have hv := V_cop.mpr (fun t ht' => h.va t (hh t ht') (ht t ht'))
  have hr : ∀ t ∈ parts z, t.r ≠ 0 := fun t h' => h.nonzero t (hh t h')
  have hD := (step_cop (w := z) fun t h' => h.ra _ (hh t h') (ht t h')).mul_left h.aw
  have hu := h.au.mul_left hv
  have hpu := Nat.mul_pos h.upos (V_pos hz h.prime)
  have hc : Slices T (step z) r.w (fun b => fourth (r.shared b) z) := by
    refine domain_slices _ _ _ _ _ z hr (fun t h' => h.rv _ (hh t h') (ht _ h')) _ ?_ ?_
    · intro b hb
      exact fourth_norm (fun t h' => h.norm _ (hh t h') (ht _ h') _
        ((in_domain.mp hb).2.2 _ h').range)
    · intro x hx y hy he hn
      exact fourth_eq (fun t h' => h.mod t (hh t h') (ht _ h') _ _ (hn _ h'))
  have hi := h.unit.mul (unit_inv ((ZMod.isUnit_iff_coprime ..).mpr hv))
  rw [collect r z B ht hv]
  simp_rw [recPhase_std]
  refine (hc.sum (step_pos hr) h.wpos hpu hD hu (J r.k z) hi).trans ?_
  have hfc : (T.card : ℝ) ≤ 2*B :=
    (Nat.cast_le.mpr <| card_filter_le ..).trans (card_box hB)
  have h₀ := coeff_nonneg a (J r.k z)
  gcongr

lemma cost_comparison (hL : Scale X L) (hA : 0 < A) (ha : a ∈ box A)
    (hb : 0 ≤ B) (hX : 2*A ≤ X)
    (ht : ((r.u * V z).divisors.card : ℝ) ≤ L) :
    (r.u * V z).divisors.card * (coeff a (J r.k z) *
      (r.w * (1 + Real.log a) + 2*B/(a:ℝ))) ≤
    L^6 * (r.w + B/A) * √A * √(ng a (J r.k z)) := by
  obtain ⟨h₁,h₂⟩ := (mem_box hA.le).mp ha
  have h₃ := hA.trans h₁
  have h₄ := hL.one
  have hl := hL.pos
  have hc := (hL.divisors (h₂.trans hX)).trans (le_self_pow₀ hL.one (by decide : 3 ≠ 0))
  have hlog := (Real.log_le_log h₃ (h₂.trans hX)).trans hL.log
  have hs : √(a:ℝ) ≤ 2*√A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hA.le,sq_sqrt h₃.le]
    linarith
  have hcost : r.w * (1 + Real.log a) + 2*B/(a:ℝ) ≤ (r.w + B/A)*(2*L) := by
    calc
      _ ≤ r.w * (1 + L) + 2*B/A := by gcongr
      _ = r.w * (1 + L) + B/A*2 := by ring
      _ ≤ r.w * (2*L) + B/A*(2*L) := by gcongr <;> linarith
      _ = _ := by ring
  have hlog0 : 0 ≤ log a := Real.log_nonneg (by exact_mod_cast pos_box ha)
  unfold coeff
  calc
    _ ≤ L * (L^3 * (2*√A) * √(ng a (J r.k z)) * ((r.w + B/A)*(2*L))) := by gcongr
    _ = L^5 * 4 * (r.w + B/A) * √A * √(ng a (J r.k z)) := by ring
    _ ≤ L^5 * L * (r.w + B/A) * √A * √(ng a (J r.k z)) := by
      have hh := hL.large
      gcongr; norm_num at hh; linarith
    _ = _ := by ring

/-- The arithmetic progression estimate (6.3) with the second class eliminated. -/
theorem completed_row (hL : Scale X L) (hA : 0 < A) (ha : a ∈ box A)
    (hb : 0 ≤ B) (hX : 2*A ≤ X)
    (h : r.Valid S H) (hz : z ∈ quads S) (ht : (r.u : ℝ) * V z ≤ X^256) :
    ‖r.bsum B z‖ ≤ L^6 * (r.w + B/A) * √A * √(ng a (J r.k z)) := by
  by_cases hv : ∀ t ∈ parts z, r.allow t
  · exact (completion (pos_box ha) h hz hv hb).trans
      (cost_comparison hL hA ha hb hX (hL.tau (by rw [Nat.cast_mul]; exact ht)))
  · simp only [bsum,test_off hv,sum_const_zero,norm_zero]
    positivity
