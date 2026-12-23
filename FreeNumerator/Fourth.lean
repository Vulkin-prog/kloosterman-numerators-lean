module

public import FreeNumerator.Moments

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real Batch

def term6 (A B W U H R : ℝ) :=
  U^2*H^2 + U^4*H^4*R^3 / √A * (1+W*A/B)

variable {S : Finset Tr} {s : Finset ℕ} {rows : Rows} {X A B W U H R L : ℝ}

theorem term6_nn (ha : 0 ≤ A) (hb : 0 ≤ B) (hw : 0 ≤ W) (hr : 0 ≤ R) :
    0 ≤ term6 A B W U H R := by unfold term6; positivity

theorem bill_6 (hL : Scale X L) (ha : 0 < A) (hb : 0 < B) (hw : 0 ≤ W) (hr : 0 ≤ R) :
    2 * thin L A B U H + 3 * broad L A B W U H R ≤
    L^16 * (A*B * term6 A B W U H R) := by
  have hl := hL.pos
  have he : √A * √A = A := Real.mul_self_sqrt ha.le
  unfold term6
  rw [mul_add (A*B),mul_add]
  refine add_le_add ?_ ?_
  · have hh := hL.large
    calc
      _ = L^15 * 8 * (A*B * (U^2*H^2)) := by unfold thin; ring
      _ ≤ L^15 * L * (A*B * (U^2*H^2)) := by gcongr; norm_num at hh; linarith
      _ = _ := by ring
  · have hs : 0 < √A := by positivity
    calc
      _ = L^7 * (6*2^34) * (A*B * (U^4*H^4*R^3 / √A * (1+W*A/B))) := by
        unfold broad front
        field_simp
        rw [sq_sqrt ha.le]
        ring
      _ ≤ L^7 * L^2 * (A*B * (U^4*H^4*R^3 / √A * (1+W*A/B))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hL.factor (by norm_num)) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact mul_le_mul_of_nonneg_right
                    (hL.pow (by decide)) (by positivity)

theorem Batch.row_moment (h : Batch S s rows X A B W U H R) (hL : Scale (X^8) L)
    (hb : 0 < B) :
    ∑ a ∈ s, ∑ b ∈ box B, moment S ((rows a).entry b) R ≤
      L^16 * (A*B * term6 A B W U H R) :=
  (sum_le_sum (fun a _ => h.win.one_row (rows a) B)).trans <|
    (h.allocate hL).trans (bill_6 hL h.apos hb h.wpos h.win.rpos.le)

def allMoment {ι : Type*} (Z : Finset ι) (S : Finset Tr) (Y : ι → Rows) (R : ℝ)
    (a b : ℕ) := ∑ j ∈ Z, moment S ((Y j a).entry b) R

theorem allMoment_nn {ι : Type*} (Z : Finset ι) (S : Finset Tr) (Y : ι → Rows) (R : ℝ)
    (a b : ℕ) : 0 ≤ allMoment Z S Y R a b := sum_nonneg fun _ _ => moment_nn ..

theorem fourth_bound {ι : Type*} {Z : Finset ι} {Y : ι → Rows}
    (h : ∀ j ∈ Z, Batch S s (Y j) X A B W U H R) (hL : Scale (X^8) L) (hb : 0 < B) :
    ∑ a ∈ s, ∑ b ∈ box B, allMoment Z S Y R a b ≤
      L^16 * (A*B * Z.card * term6 A B W U H R) := by
  unfold allMoment
  simp_rw [sum_comm (t := Z) (s := box B)]
  rw [sum_comm]
  exact (sum_pos_bound (fun j hj => (h _ hj).row_moment hL hb)).trans (by apply le_of_eq; ring)

/-- Lemma 6.1 for arbitrary bounded shared phases, arbitrary subsets of
the first dyad and any family of shared frequencies, with R denoting R_g. -/
theorem lemma_6_1 {ι : Type*} {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X A B W U H R : ℝ}, 2 ≤ X → 0 < B → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ {S : Finset Tr} {s : Finset ℕ} (Z : Finset ι) (Y : ι → Rows),
    (∀ j ∈ Z, Batch S s (Y j) X A B W U H R) →
    ∑ a ∈ s, ∑ b ∈ box B, allMoment Z S Y R a b ≤
      C * X^ε * (A*B * Z.card * term6 A B W U H R) := by
  obtain ⟨C,hC,h⟩ := Scale.stretch 8 16 (by decide) he
  refine ⟨C,hC,?_⟩
  intro X A B W U H R hx hb ha hw hr S s Z Y hy
  obtain ⟨L,hL,hb'⟩ := h X hx
  exact (fourth_bound hy hL hb).trans (mul_le_mul_of_nonneg_right hb'
    (mul_nonneg (by positivity) (term6_nn ha hb.le hw hr)))

