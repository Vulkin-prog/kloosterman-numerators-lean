module

public import FreeNumerator.LogPowers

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


lemma SW.mono {H' : ℝ} (h : SW Y H t α) (hh : H' ≤ H) : SW Y H' t α :=
  fun _ hf he => h _ hf (he.trans hh)

lemma mods_pos (hb : 0 < B) : 0 < moduli B ∧ 0 < 3*order B := by
  unfold moduli order; constructor <;> positivity

def smallTwists (z : Data) (M N Q₀ H t : ℝ) :=
  ∀ q ∈ upto (2*Q₀), SW N H t z.β ∨ SW M H t (z.α q)

/-- Second assertion of Theorem 12.1. At a requested log saving B the
hypothesis needs only one pair of log powers. Its constant T is uniform.
The side satisfying the small-character hypothesis can even vary with q. -/
theorem thm_12_1_sw (hη : 0 < η) (hb : 0 < B) (ht : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ ε A : ℝ} {mode : Bool} {z : Data} {u : Region},
      0 ≤ ε → Distribution M N Q₀ ε → Valid mode M N Q₀ A z u →
      A ≤ (M*N)^(saving mode (omega0 M N Q₀)-η) →
      smallTwists z M N Q₀ (ell (M*N)^moduli B) (accuracy (M*N) B T) →
      cost z u Q₀ 1 ≤ C * (M*N) / ell (M*N)^B := by
  obtain ⟨C₀,h₀,he⟩ := thm_12_1_cut (half_pos hη)
  obtain ⟨C₁,h₁,hc⟩ := ell_power hb (half_pos hη)
  obtain ⟨C₂,h₂,hr⟩ := ell_power (by linarith : 0 < B+10) (by norm_num : (0:ℝ) < 1/128)
  let C := (C₀*C₁ + ((2:ℝ)^21)^10*C₂) + ((2:ℝ)^21)^5*2*(T+2)
  have hc' : 1 ≤ C := by
    have := zero_lt_one.trans_le h₂
    exact (one_le_mul_of_one_le_of_one_le h₀ h₁).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨C,hc',fun {M N Q₀ ε A mode z u} hε h v ha hs => ?_⟩
  have hx := h.x
  have hp := h.xp
  have hl := ell_pos hx
  have hv := h.room hε
  have hf := removal_one hb hx
  have hg (q : ℕ) (hq : q ∈ upto (2*Q₀)) :
      SW N (removal (M*N) B * splitAt (M*N) B) (accuracy (M*N) B T) z.β ∨
      SW M (removal (M*N) B * splitAt (M*N) B) (accuracy (M*N) B T) (z.α q) :=
    (hs _ hq).imp (fun e => e.mono (allowed hx B)) (fun e => e.mono (allowed hx B))
  have htt : 0 ≤ accuracy (M*N) B T := by unfold accuracy; positivity
  have hd := restore_total hv v hf htt (split_pos hx B) hg
  have hcut := he hε h hf (removal_u hx B) v
  have hu := first_cost hx ha (zero_le_one.trans h₀) (hc _ hx)
  have hw := remove_cost hx h₂ (hr _ hx)
  have ha' := hcut.trans (mul_le_mul_of_nonneg_left (add_le_add hu hw) hp.le)
  exact (hd.trans (add_le_add ha' (restore_cost hx ht B))).trans_eq (by unfold C; ring)
