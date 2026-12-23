module

public import FreeNumerator.Scale

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {X L ε : ℝ} {a b k : ℕ}

theorem Scale.stretch (K k : ℕ) (hk : K ≠ 0) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → ∃ L, Scale (X^K) L ∧ L^k ≤ C*X^ε := by
  have hp : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨C,hC,h⟩ := Scale.absorb k (ε := ε/K) (by positivity)
  refine ⟨C,hC,fun X hx => ?_⟩
  have h1 : 1 ≤ X := by linarith
  obtain ⟨L,hL,hb⟩ := h (X^K) (hx.trans (le_self_pow₀ h1 hk))
  rw [← Real.rpow_natCast_mul (by linarith),mul_div_cancel₀ _ hp.ne'] at hb
  exact ⟨L,hL,hb⟩

theorem Scale.tau_abs (h : Scale X L) {j : ℤ} (hj : |(j : ℝ)| ≤ X^256) :
    (j.natAbs.divisors.card : ℝ) ≤ L := by
  apply h.tau
  rwa [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem Scale.tau_low (h : Scale X L) {j : ℤ} (hj : |(j : ℝ)| ≤ X) :
    (j.natAbs.divisors.card : ℝ) ≤ L :=
  h.tau_abs (hj.trans (le_self_pow₀ h.xone (by decide)))

theorem Scale.pow {m n : ℕ} (h : Scale X L) (hm : m ≤ n) : L ^ m ≤ L ^ n :=
  pow_le_pow_right₀ h.one hm

theorem Scale.factor (h : Scale X L) {c : ℝ} (hc : c ≤ 1099511627776) : c ≤ L^2 :=
  hc.trans (by have := h.large; norm_num at this; nlinarith)

theorem Scale.xpow {m n : ℕ} (h : Scale X L) (hm : m ≤ n) : X ^ m ≤ X ^ n :=
  pow_le_pow_right₀ h.xone hm
