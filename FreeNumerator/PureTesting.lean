module

public import FreeNumerator.Atoms
public import FreeNumerator.Weights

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


variable {c₀ : ℕ → ℕ}

def pure (β : ℕ → ℂ) (c : ℕ → ℕ) (ξ : ℕ → ℝ) : Data :=
  ⟨fun q m => phase (m*ξ q),β,c⟩
def halfPhase (β : ℕ → ℂ) (c : ℕ → ℕ) (ξ : ℕ → ℝ) : Data :=
  ⟨fun q m => (2:ℂ)⁻¹*phase (m*ξ q),β,c⟩

lemma half_l2 (hm : 0 ≤ M) (ξ : ℝ) :
    l2 (box M) (fun m => (2:ℂ)⁻¹*phase (m*ξ)) ≤ √M := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_sq,sq_sqrt hm]
  simp only [norm_mul,norm_inv,Complex.norm_ofNat,phase_norm,mul_one,sum_const,nsmul_eq_mul]
  linarith [card_box hm]

lemma half_fourier (M ξ : ℝ) :
    FourierNorm M 1 (fun m => (2:ℂ)⁻¹*phase (m*ξ)) :=
  atoms ({()} : Finset Unit) (fun _ => (2:ℂ)⁻¹) (fun _ => ξ)
    (by norm_num) (fun _ _ => by simp)

theorem twice (β : ℕ → ℂ) (c : ℕ → ℕ) (ξ : ℕ → ℝ) (u : Region) (q : ℕ) :
    Csum (pure β c ξ) u 1 q = 2 * Csum (halfPhase β c ξ) u 1 q := by
  simp only [Csum,pure,halfPhase,domain,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cumulative_times (h0 : 1 ≤ Q₀) {f g : ℕ → ℝ}
    (ht : 0 ≤ t) (he : ∀ q, f q = t*g q) :
    cumulative Q₀ f ≤ t * cumulative Q₀ g := by
  have hh (Q : ℝ) : measureQ Q f = t * measureQ Q g := by
    simp only [measureQ,he,mul_pow,← mul_sum]
    rw [mul_left_comm Q,sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]
  have hb := bounded_means h0 g
  have hp := (sqrt_nonneg _).trans (le_csSup hb
    (show measureQ 1 g ∈ _ from ⟨1,⟨le_rfl,h0⟩,rfl⟩))
  rw [cumulative,cumulative,mul_add,mul_sum]
  refine add_le_add (le_of_eq <| sum_congr rfl fun _ _ => he _) (Real.sSup_le ?_ (mul_nonneg ht hp))
  rintro _ ⟨Q,hQ,rfl⟩
  dsimp only
  rw [hh]
  exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨Q,hQ,rfl⟩) ht

lemma half_cost (h0 : 1 ≤ Q₀) (β : ℕ → ℂ) (c : ℕ → ℕ) (ξ : ℕ → ℝ) (u : Region) :
    cost (pure β c ξ) u Q₀ 1 ≤ 2 * cost (halfPhase β c ξ) u Q₀ 1 := by
  apply cumulative_times h0 (by norm_num)
  exact fun q => by rw [twice,norm_mul,Complex.norm_ofNat]

/-- Every reduced class, frequency and admissible region can be chosen
independently at each modulus. -/
def PureBound (M N Q₀ : ℝ) (β : ℕ → ℂ) (B : ℝ) :=
  ∀ (c : ℕ → ℕ) (ξ : ℕ → ℝ) (u : Region),
    (∀ q ∈ upto (2*Q₀), (c q).Coprime q) →
    (∀ q ∈ upto (2*Q₀), Segment N (u.I q)) →
    (∀ q ∈ upto (2*Q₀), Segment M (u.J q)) →
    (∀ q ∈ upto (2*Q₀), Steady (u.h q)) →
    cost (pure β c ξ) u Q₀ 1 ≤ B

lemma positive_margin (he : 0 < ε) (h : Distribution M N Q₀ ε) :
    1 ≤ (M*N)^(saving true (omega0 M N Q₀)-ε/8) := by
  apply one_le_rpow h.xgt.le
  change 0 ≤ 40*omega0 M N Q₀/47 - ε/8
  linarith [h.saved he.le]

theorem from_SW (he : 0 < ε) (hb : 0 < B) (ht : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ : ℝ} {β : ℕ → ℂ},
      Distribution M N Q₀ ε → l2 (box N) β ≤ √N →
      SW N (ell (M*N)^moduli B) (accuracy (M*N) B T) β →
      PureBound M N Q₀ β (C*(M*N)/ell (M*N)^B) := by
  obtain ⟨C,hc,h⟩ := thm_12_1_sw (by positivity : 0 < ε/8) hb ht
  refine ⟨2*C,by linarith,fun {M N Q₀ β} hr hβ hs c ξ u hu hi hj hh => ?_⟩
  have v : Valid true M N Q₀ 1 (halfPhase β c ξ) u :=
    ⟨zero_le_one,hu,hβ,fun q _ => half_l2 (zero_le_one.trans hr.m) (ξ q),hi,hj,hh,
      fun a => by contradiction,fun q _ => half_fourier M (ξ q)⟩
  have hh := h he.le hr v (positive_margin he hr) (fun _ _ => Or.inl hs)
  exact (half_cost hr.q β c ξ u).trans ((mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
