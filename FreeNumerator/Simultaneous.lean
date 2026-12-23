module

public import FreeNumerator.BoxSums

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


/-- Endpoint and reduced residue may vary with the modulus. -/
def admissible (x : ℝ) (q : ℕ) (u : ℕ × ℝ) :=
  u.1.Coprime q ∧ x ≤ u.2 ∧ u.2 ≤ 2*x

abbrev Test := ℕ → ℕ → ℝ → ℂ

def Uniform (x Q B : ℝ) (f : Test) :=
  ∀ u : ℕ → ℕ × ℝ, (∀ q ∈ upto Q, admissible x q (u q)) →
    ∑ q ∈ upto Q, ‖f q (u q).1 (u q).2‖ ≤ B

def test (x : ℝ) (a : ℕ → ℝ) : Test := fun q c y => discrepancy x y q c a
def maximum (x : ℝ) (a : ℕ → ℝ) :=
  envelope (admissible x) (fun q u => discrepancy x u.2 q u.1 a)

variable {ι : Type*} {A B : ℝ} {f g : Test}

lemma Uniform.congr (h : Uniform x Q B f) (he : ∀ q c y, f q c y = g q c y) : Uniform x Q B g := by
  rwa [← show f = g from funext fun _ => funext fun _ => funext fun _ => he ..]

lemma Uniform.smul (h : Uniform x Q B f) (hb : 0 ≤ B) {r : ℝ} (hr : |r| ≤ A) :
    Uniform x Q (A*B) (fun q c y => (r:ℂ)*f q c y) := by
  intro u hu
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h _ hu) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hr hb)

lemma add_up (s : Finset ι) (f : ι → Test) (h : ∀ i ∈ s, Uniform x Q B (f i))
    (hs : (s.card:ℝ) ≤ A) (hb : 0 ≤ B) :
    Uniform x Q (A*B) (fun q c y => ∑ i ∈ s, f i q c y) := by
  intro u hu
  refine (sum_le_sum (fun q _ => norm_sum_le s (fun i => f i q (u q).1 (u q).2))).trans ?_
  rw [sum_comm]
  exact (sum_pos_bound (fun i hi => h i hi u hu)).trans (mul_le_mul_of_nonneg_right hs hb)

lemma supremum (S : Finset ℕ) (hx : 0 ≤ x) (a : ℕ → ℝ)
    (h : ∀ u : ℕ → ℕ × ℝ, (∀ q ∈ S, admissible x q (u q)) →
      ∑ q ∈ S, ‖discrepancy x (u q).2 q (u q).1 a‖ ≤ B) :
    ∑ q ∈ S, maximum x a q ≤ B := by
  induction S using Finset.induction_on generalizing B with
  | empty => simpa using h (fun _ => (1,x)) (by simp)
  | @insert q S hq ih =>
    have he (v : ℕ × ℝ) (hv : admissible x q v) :
        ‖discrepancy x v.2 q v.1 a‖ ≤ B - ∑ i ∈ S, maximum x a i := by
      rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      apply ih
      intro u hu
      let z := Function.update u q v
      have hh := h z (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hs
        · simpa [z] using hv
        · simpa [z,ne_of_mem_of_not_mem hs hq] using hu i hs)
      have hi : ∑ i ∈ S, ‖discrepancy x (z i).2 i (z i).1 a‖ =
          ∑ i ∈ S, ‖discrepancy x (u i).2 i (u i).1 a‖ :=
        sum_congr rfl fun i hi' => by
          rw [show z i = u i from Function.update_of_ne (ne_of_mem_of_not_mem hi' hq) _ _]
      rw [sum_insert hq,hi,show z q = v by simp [z],add_comm] at hh
      exact le_sub_iff_add_le.mpr hh
    rw [sum_insert hq,← le_sub_iff_add_le]
    refine Real.sSup_le ?_ ((norm_nonneg _).trans (he (1,x)
      ⟨Nat.coprime_one_left _,le_rfl,by dsimp; linarith⟩))
    rintro _ ⟨v,hv,rfl⟩
    exact he v hv

lemma Uniform.maximum_le {a : ℕ → ℝ} (h : Uniform x Q B (test x a)) (hx : 0 ≤ x) :
    ∑ q ∈ upto Q, maximum x a q ≤ B := supremum _ hx a h

