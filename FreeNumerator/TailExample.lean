module

public import FreeNumerator.Conductors
public import FreeNumerator.LocalPrime

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
namespace Conduct
variable {X Q σ : ℝ} {q k : ℕ}

/-- The second term of the relative error in the balanced example
after Proposition 11.1, with its exact saving. -/
theorem balanced_term (hx : 1 ≤ X) (hq : 1 ≤ Q) (hQ : Q ≤ X^(35/69:ℝ)) (σ : ℝ) :
    √((1+Q/√X)*X^(1/2-1/138-σ/2)/√X) ≤ √2*X^(-σ/4) := by
  have hp := zero_lt_one.trans_le hx
  have hq' := zero_lt_one.trans_le hq
  have hr : Q / √X ≤ X^(1/138:ℝ) := (div_le_div_of_nonneg_right hQ
    (sqrt_nonneg X)).trans (by rw [sqrt_eq_rpow,← rpow_sub hp]; norm_num)
  have he : 1 ≤ X^(1/138:ℝ) := one_le_rpow hx (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  calc
    _ ≤ (2*X^(1/138:ℝ))*X^(1/2-1/138-σ/2)/√X := by gcongr; linarith
    _ = _ := by
      rw [mul_assoc,← rpow_add hp, mul_div_assoc,sqrt_eq_rpow,← rpow_sub hp,
        ← rpow_mul_natCast hp.le]
      congr 2
      push_cast
      ring

/-- Finite version of the upper bound on the gcd for every remaining frequency. -/
theorem balanced_tail (hx : 1 ≤ X) (hs : 2 ≤ X^(σ/2)) (hq : 1 ≤ Q)
    (hQ : Q ≤ X^(35/69:ℝ)) (h : q ∈ box Q)
    (hk : k ∈ highSet (X^(1/2-1/138-σ/2)) q) :
    (q.gcd k : ℝ) < X^(1/69+σ) := by
  have hp := zero_lt_one.trans_le hx
  have he : (q.gcd k : ℝ) * (denom q k:ℝ) = q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left q k)
  apply lt_of_mul_lt_mul_right _ (rpow_nonneg hp.le (1/2-1/138-σ/2))
  calc
    _ < (q.gcd k : ℝ) * (denom q k:ℝ) :=
      mul_lt_mul_of_pos_left (mem_filter.mp hk).2
        (by exact_mod_cast Nat.gcd_pos_of_pos_left k (pos_box h))
    _ = _ := he
    _ ≤ 2*Q := le_box (zero_le_one.trans hq) h
    _ ≤ X^(σ/2)*X^(35/69:ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hp,← rpow_add hp]; congr 1; ring
