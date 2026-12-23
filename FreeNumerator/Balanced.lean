module

public import FreeNumerator.Totals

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


theorem upto_mono (h : Q ≤ Q₀) : upto Q ⊆ upto Q₀ :=
  fun _ hq => mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2.trans (Nat.floor_mono h)⟩

theorem balanced_room (hx : 16 ≤ X) (he : 0 ≤ ε) (he' : ε ≤ 1/138) :
    Room (√X) (√X) (X^(35/69-ε)) (X^(69/80*ε)) := by
  have hp : 0 < X := by linarith
  have hh : 1 < X := by linarith
  have hn := one_le_sqrt.mpr hh.le
  have hq : 1 ≤ X^(35/69-ε) := one_le_rpow hh.le (by linarith)
  have heq : mu0 (√X) (√X) = 1/2 := by
    rw [mu0,mul_self_sqrt hp.le,log_sqrt hp.le,div_eq_iff (log_pos hh).ne']; ring
  have ht : theta0 (√X) (√X) (X^(35/69-ε)) = 35/69-ε := by
    rw [theta0,mul_self_sqrt hp.le,log_rpow hp,mul_div_cancel_right₀ _ (log_pos hh).ne']
  have hv : 69/80*ε ≤ omega0 (√X) (√X) (X^(35/69-ε)) := by
    rw [omega0,heq,ht,margin]
    apply le_min <;> apply le_min <;> linarith
  have hu := room_of_rate hn hn hq (by rw [mul_self_sqrt hp.le];exact hh)
    (by positivity) hv
  rwa [mul_self_sqrt hp.le] at hu

/-- Theorem 1.1 with the two versions of the maximum. All positive exponents
strictly below (69/94) min(ε,1/138) are admissible, including for the product cutoff. -/
theorem thm_1_1 (he : 0 < ε) (hd : δ < 69/94 * min ε (1/138)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℝ}, 16 ≤ X → ∀ β : ℕ → ℂ, l2 (box √X) β ≤ √(√X) →
      (∑ q ∈ upto (X^(35/69-ε)), balancedMax (√X) (√X) β q) ≤ C*X^(1-δ) ∧
      (∑ q ∈ upto (X^(35/69-ε)), balancedProductMax (√X) (√X) β q) ≤ C*X^(1-δ) := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (2*80) 27 (by decide) (sub_pos.mpr hd)
  refine ⟨C,hC,fun {X} hx β hβ => ?_⟩
  have hp : 0 < X := by linarith
  let e := min ε (1/138)
  have hr := balanced_room (ε := e) hx (by unfold e; positivity) (min_le_right ..)
  obtain ⟨L,hL,hb⟩ := h X (by linarith)
  rw [pow_mul] at hL
  have hs : 69/94*e ≤ 40/47*(69/80*e) := le_of_eq (by ring)
  have hh := rate_to_power (by linarith : 1 ≤ X) hC hb hs
  have hu := hr.total_balanced (by rwa [mul_self_sqrt hp.le]) (by rwa [mul_self_sqrt hp.le]) hβ
  rw [mul_self_sqrt hp.le] at hu
  have hsub := upto_mono (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
    (sub_le_sub_left (min_le_left ε (1/138)) (35/69)))
  exact ⟨(sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => envelope_nn ..)).trans (hu.1.trans hh),
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => envelope_nn ..)).trans (hu.2.trans hh)⟩
