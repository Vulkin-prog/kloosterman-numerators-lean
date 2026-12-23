module

public import FreeNumerator.Restoration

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


theorem bounded_means (h0 : 1 ≤ Q₀) (f : ℕ → ℝ) :
    BddAbove ((fun Q => measureQ Q f) '' Set.Icc 1 Q₀) := by
  refine ⟨√(Q₀ * ∑ q ∈ upto (2*Q₀), f q^2),?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  have hp := zero_lt_one.trans_le h0
  exact sqrt_le_sqrt (mul_le_mul hQ.2 (sum_le_sum_of_subset_of_nonneg
    (subset_level hQ.1 hQ.2) (fun _ _ _ => sq_nonneg _)) (by positivity) hp.le)

theorem cumulative_lower (h0 : 1 ≤ Q₀) (f : ℕ → ℝ) :
    ∑ q ∈ upto Q₀, f q ≤ cumulative Q₀ f :=
  le_add_of_nonneg_right ((sqrt_nonneg _).trans (le_csSup (bounded_means h0 f)
    (show measureQ 1 f ∈ _ from ⟨1,⟨le_rfl,h0⟩,rfl⟩)))

theorem cumulative_test (h0 : 1 ≤ Q₀) (f : ℕ → ℝ)
    (hf : ∀ q, 0 ≤ f q) (hq : q ∈ upto Q₀) : f q ≤ cumulative Q₀ f :=
  (single_le_sum (f := f) (fun _ _ => hf _) hq).trans (cumulative_lower h0 f)

theorem cumulative_diff (h0 : 1 ≤ Q₀) (f g : ℕ → ℂ) (he : f 1 = g 1) (hb : 0 ≤ B)
    (h : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → rms Q (fun q => f q-g q) ≤ B) :
    cumulative Q₀ (fun q => ‖f q‖) ≤
      cumulative Q₀ (fun q => ‖g q‖) + (4*log Q₀+5)*B := by
  let G := sSup ((fun Q => measureQ Q (fun q => ‖g q‖)) '' Set.Icc 1 Q₀)
  have hg (Q : ℝ) (hq : 1 ≤ Q) (hx : Q ≤ Q₀) : rms Q g ≤ G := by
    rw [← measureQ_rms (zero_le_one.trans hq)]
    exact le_csSup (bounded_means h0 _) ⟨Q,⟨hq,hx⟩,rfl⟩
  have hv : 0 ≤ G := (rms_nn ..).trans (hg 1 le_rfl h0)
  have hp (q : ℕ) : ‖f q‖ ≤ ‖g q‖+‖f q - g q‖ :=
    (congrArg norm (add_sub_cancel ..).symm).le.trans (norm_add_le ..)
  have hu : sSup ((fun Q => measureQ Q (fun q => ‖f q‖)) '' Set.Icc 1 Q₀) ≤ G+B := by
    refine Real.sSup_le ?_ (add_nonneg hv hb)
    rintro _ ⟨Q,hQ,rfl⟩
    dsimp only
    rw [measureQ_rms (zero_le_one.trans hQ.1)]
    exact (rms_pair (g := g) (h := fun q => f q-g q) (fun q _ => hp q)).trans
      (add_le_add (hg Q hQ.1 hQ.2) (h Q hQ.1 hQ.2))
  have hs := sum_upto (f := fun q => ‖f q - g q‖) h0 (fun _ => norm_nonneg _)
    (by rw [he,sub_self,norm_zero]) hb (fun Q hq hx => by
      rw [measureQ_rms (zero_le_one.trans hq)]; exact h Q hq hx)
  have ht := sum_le_sum (s := upto Q₀) fun q _ => hp q
  rw [sum_add_distrib] at ht
  unfold cumulative
  unfold G at hu
  linarith

theorem restore_total (hr : Room M N Q₀ R) (v : Valid mode M N Q₀ A z u)
    (hf : 1 ≤ F) (ht : 0 ≤ t) (hu : 0 < U)
    (hs : ∀ q ∈ upto (2*Q₀), SW N (F*U) t z.β ∨ SW M (F*U) t (z.α q)) :
    cost z u Q₀ 1 ≤ cost z u Q₀ F + logarithm (M*N)^5*F^2*(2*loss U t*(M*N)) := by
  have p := logarithm_logs hr.xone
  have hz := p.pos; have hx := hr.xp; have hl := loss_nn hu ht
  have hh (Q : ℝ) (hq : 1 ≤ Q) (hx : Q ≤ Q₀) :
      rms Q (fun q => Csum z u 1 q - Csum z u F q) ≤
      logarithm (M*N)^2 * localCost (M*N) (logarithm (M*N)) F U t :=
    restoration p hr.m hr.n hq (hx.trans hr.qx) ht hu hf
      (v.extract hq hx).1 (v.extract hq hx).2.1
      (fun q hq' => hs q (subset_level hq hx hq'))
  have hb : 0 ≤ logarithm (M*N)^2 * localCost (M*N) (logarithm (M*N)) F U t :=
    by unfold localCost; positivity
  exact (cumulative_diff hr.q (Csum z u 1) (Csum z u F)
    (by rw [vanish z u le_rfl,vanish z u hf]) hb hh).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (sum_log p hr.q hr.qx) hb).trans_eq (by unfold localCost; ring)))
