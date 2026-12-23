module

public import FreeNumerator.Moving

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
open FreeNumerator.Tree
variable {h : ℕ → ℝ} {hs : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}


/-- The two quantities in the cumulative estimate, including the supremum over real scales. -/
def cumulative (Q₀ : ℝ) (f : ℕ → ℝ) :=
  (∑ q ∈ upto Q₀, f q) + sSup ((fun Q => measureQ Q f) '' Set.Icc 1 Q₀)

theorem measureQ_l1 (hp : 0 ≤ Q) (f : ℕ → ℝ) :
    ∑ q ∈ box Q, f q ≤ 2*measureQ Q f := by
  apply le_of_sq_le_sq _ (by unfold measureQ; positivity)
  rw [measureQ,mul_pow,sq_sqrt (by positivity),← mul_assoc]
  exact sum_sq_bound.trans (mul_le_mul_of_nonneg_right
    (by linarith [card_box hp]) (by positivity))

theorem sum_upto (h0 : 1 ≤ Q₀) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) (h1 : f 1 = 0)
    (hb : 0 ≤ B) (h : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → measureQ Q f ≤ B) :
    ∑ q ∈ upto Q₀, f q ≤ (2*log Q₀+2)*(2*B) := by
  have hp := zero_lt_one.trans_le h0
  have he (W : ℝ) (hw : W ∈ cover 2 Q₀) : ∑ q ∈ box W, f q ≤ 2*B := by
    obtain ⟨_,hW,hW'⟩ := mem_filter.mp hw
    exact (measureQ_l1 (cover_pos hw).le f).trans (by gcongr; exact h W (by linarith) hW'.le)
  have hc : ((cover 2 Q₀).card:ℝ) ≤ 2*log Q₀+2 := by
    refine le_trans (Nat.cast_le.mpr <| (card_filter_le ..).trans card_image_le) ?_
    have hl := log_nonneg h0
    rw [levels,card_range,Nat.cast_add,Nat.cast_ofNat];gcongr; exact Nat.floor_le (by positivity)
  refine le_trans ?_ ((sum_pos_bound he).trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  refine le_trans (b := ∑ q ∈ upto Q₀, ∑ W ∈ cover 2 Q₀, if q ∈ box W then f q else 0) ?_ ?_
  · refine sum_le_sum fun q hq => ?_
    have hh (W : ℝ) (_ : W ∈ cover 2 Q₀) : 0 ≤ if q ∈ box W then f q else 0 :=
      ite_nonneg (hf _) le_rfl
    by_cases h : q = 1
    · exact (h.symm ▸ h1 : f q = 0).le.trans (sum_nonneg hh)
    obtain ⟨hq,ht⟩ := (mem_upto hp.le).mp hq
    obtain ⟨W,hw,hm⟩ := cover_mem hq (show (2:ℝ) ≤ q by exact_mod_cast (show 2 ≤ q by omega)) ht
    exact le_trans (ite_eq_left hm).symm.le (single_le_sum hh hw)
  · rw [sum_comm]
    refine sum_le_sum fun W _ => ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) fun q _ _ => hf q

theorem cumulative_bound (h0 : 1 ≤ Q₀) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) (h1 : f 1 = 0)
    (hb : 0 ≤ B) (h : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → measureQ Q f ≤ B) :
    cumulative Q₀ f ≤ (4*log Q₀+5)*B := by
  rw [cumulative,show (4*log Q₀+5)*B = (2*log Q₀+2)*(2*B)+B by ring]
  refine add_le_add (sum_upto h0 hf h1 hb h) (Real.sSup_le ?_ hb)
  rintro _ ⟨Q,hQ,rfl⟩
  exact h Q hQ.1 hQ.2

theorem cumulative_first (h0 : 1 ≤ Q₀) (f : ℕ → ℝ)
    (hB : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → measureQ Q f ≤ B) :
    ∑ q ∈ upto Q₀, f q ≤ cumulative Q₀ f := by
  have h : BddAbove ((fun Q => measureQ Q f) '' Set.Icc 1 Q₀) := by
    refine ⟨B,?_⟩; rintro _ ⟨Q,hQ,rfl⟩;exact hB Q hQ.1 hQ.2
  exact le_add_of_nonneg_right <| (sqrt_nonneg _).trans (le_csSup h
    (show measureQ 1 f ∈ _ from ⟨1,⟨le_rfl,h0⟩,rfl⟩))

theorem delta_one (c n : ℕ) : delta 1 c n = 0 := by
  rw [delta,ite_eq_left (Subsingleton.elim ..)]
  simp

theorem residual_one (M D ξ : ℝ) (c m n : ℕ) : residual M D ξ 1 c m n = 0 := by
  have hz (x : ZMod 1) : x = 0 := Subsingleton.elim _ _
  have he (k : ℕ) : centered 1 c k n = 0 := by
    simp [centered,recPhase,hz,average,denom]
  simp [residual,delta_one,localCoeff,he]

theorem envelope_vanish {p : ℕ → ι → Prop} {f : ℕ → ι → ℂ}
    (h : ∀ w, p q w → f q w = 0) : envelope p f q = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (envelope_nn ..)
  rintro _ ⟨w,hw,rfl⟩; rw [h w hw,norm_zero]
