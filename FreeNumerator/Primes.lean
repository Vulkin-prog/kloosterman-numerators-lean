module

public import FreeNumerator.BoxTotal

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


/-- The full assertion for a prescribed exponent and a prescribed family
of lengths. Both the collection and the free position can vary with x. -/
def Saving (k : ℕ) (α θ δ : ℝ) :=
  ∃ C x₀ : ℝ, 1 ≤ C ∧ 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ S : Selection,
    Allowed x α k S →
      ∑ q ∈ upto (x^θ), maximum x (sequence x k S) q ≤ C*x^(1-δ)

lemma slack_exists (ha : α ≤ 1) (ht : 0 < θ) (hd : 0 < δ) (hg : δ < rate α θ) :
    ∃ γ η : ℝ, δ < γ ∧ γ ≤ 1 ∧ 0 < η ∧ θ+η ≤ 1 ∧ γ ≤ rate (α-η) (θ+η) := by
  have ht' : θ < 1 := by
    rcases lt_max_iff.mp hg with h | h
    · linarith
    have hh := h.trans_le ((min_le_right ..).trans (min_le_right ..))
    linarith
  let γ := (rate α θ + δ)/2
  have hg1 : δ < γ := by unfold γ; linarith
  have hg2 : γ < rate α θ := by unfold γ; linarith
  let η := min ((rate α θ - γ)/2) (1-θ)
  have he : 0 < η := lt_min (by linarith) (by linarith)
  have h1 : η ≤ (rate α θ - γ)/2 := min_le_left ..
  have h2 : η ≤ 1-θ := min_le_right ..
  exact ⟨γ,η,hg1,(hg2.trans (rate_lt ha ht)).le,he,by linarith,
    le_trans (by linarith) (stability he.le)⟩

/-- A quantitative form, including the range θ < α by direct counting.
No lower bound on k is needed for this estimate on selected rows. -/
theorem quantitative (k : ℕ) (h0 : 0 ≤ α) (ha : α ≤ 1) (ht : 0 < θ)
    (hd : 0 < δ) (hg : δ < rate α θ) : Saving k α θ δ := by
  obtain ⟨γ,η,hγ,h1,hη,h2,h3⟩ := slack_exists ha ht hd hg
  obtain ⟨C,hC,h⟩ := Scale.stretch 320 (10*k+33) (by decide) (sub_pos.mpr hγ)
  refine ⟨C,max 64 ((4:ℝ)^η⁻¹),hC,by exact le_max_of_le_left (by norm_num),?_⟩
  intro x hx S hs
  obtain ⟨hx,he⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  have he' : 4 ≤ x^η :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hp.le hη).mp he
  obtain ⟨L,hL,hb⟩ := h x (by linarith)
  have hr : Setup x α θ γ η L :=
    ⟨hx,he',hL,h0,ha,ht,h2,hη,hd.trans hγ,h1,h3⟩
  refine (hr.total hs).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  rw [mul_assoc,← rpow_add hp,show γ-δ+(1-γ)=1-δ by ring]

/-- Corollary 13.1 on any subcollection of the dyadic Heath-Brown boxes,
with a uniform maximum over the class and upper endpoint. -/
theorem cor_13_1 (hk : 2 ≤ k) (ha : 37/76 < α) (ha' : α < 1) (ht : 0 < θ)
    (ht' : θ < (16+38*α)/69) :
    (∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, (n:ℝ) ≤ 2*x →
      sequence x k (boxes x) n = ArithmeticFunction.vonMangoldt n) ∧
    ∃ δ : ℝ, 0 < δ ∧ Saving k α θ δ := by
  have hh := rate_pos ha ht'
  exact ⟨fun _ hx _ hn => full_sequence (by omega) hx hn,rate α θ/2,by positivity,
    quantitative k (by linarith) ha'.le ht (by positivity) (by linarith)⟩

