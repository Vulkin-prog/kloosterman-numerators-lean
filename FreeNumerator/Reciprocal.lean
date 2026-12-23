module

public import FreeNumerator.Estermann

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod RML.ExpSum.Weil

variable {q d : ℕ}

theorem inv_times {x y : ZMod q} (hx : IsUnit x) (hy : IsUnit y) :
    (x*y)⁻¹ = x⁻¹*y⁻¹ := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [← Units.val_mul,inv_coe_unit,inv_coe_unit,inv_coe_unit,mul_inv,Units.val_mul]

theorem unit_inv {x : ZMod q} (hx : IsUnit x) : IsUnit x⁻¹ :=
  IsUnit.of_mul_eq_one _ (inv_mul_of_unit _ hx)

theorem inv_map {x : ZMod q} (hd : d ∣ q) (hx : IsUnit x) :
    castHom hd (ZMod d) x⁻¹ = (castHom hd (ZMod d) x)⁻¹ := by
  obtain ⟨x,rfl⟩ := hx
  rw [inv_coe_unit]
  change ((unitsMap hd x⁻¹ : (ZMod d)ˣ) : ZMod d) =
    ((unitsMap hd x : (ZMod d)ˣ) : ZMod d)⁻¹
  rw [map_inv,inv_coe_unit]

namespace Kl
variable [NeZero q]

theorem scale_recip (a x y : ZMod q) (hx : IsUnit x) :
    reciprocalPhase q a (x*y) = reciprocalPhase q (a*x⁻¹) y := by
  unfold reciprocalPhase
  by_cases hy : IsUnit y
  · rw [ite_eq_left (hx.mul hy),ite_eq_left hy,inv_times hx hy,mul_assoc]
  simp [hy,show ¬ IsUnit (x*y) from fun h => hy (isUnit_of_mul_isUnit_right h)]

def coeff (q : ℕ) (j : ℤ) := (q.divisors.card : ℝ)^3 * Real.sqrt q * Real.sqrt (ng q j)

theorem coeff_nonneg (q : ℕ) (j : ℤ) : 0 ≤ coeff q j := by unfold coeff; positivity

theorem k_bound (j : ℤ) {u : ZMod q} (hu : IsUnit u) (b : ZMod q) :
    ‖kloostermanUnitSum q (j*u) b‖ ≤ coeff q j := by
  obtain ⟨a,rfl⟩ := intCast_surjective u
  obtain ⟨b,rfl⟩ := intCast_surjective b
  rw [mul_comm,← Int.cast_mul]
  have h := with_gcd q (a*j) b
  unfold ng at h
  rw [Int.natAbs_mul,((int_unit _ _).mp hu).gcd_mul_left_cancel_right] at h
  exact h

theorem reciprocal_interval (j : ℤ) {u : ZMod q} (hu : IsUnit u) (x : ZMod q) (K : ℕ) :
    ‖∑ i ∈ range K, reciprocalPhase q (j*u) (x+i)‖ ≤
      coeff q j * (1 + Real.log q + K / (q:ℝ)) := by
  have hc : ‖centeredIntervalSum q (j*u) x K‖ ≤ coeff q j * (1 + Real.log q) := by
    refine centeredIntervalSum_norm_le_of_dft_bound _ _ _ (coeff_nonneg _ _) ?_
    intro h hh
    rw [dft_centeredReciprocalPhase_nonzero _ _ hh]
    exact k_bound _ hu _
  have hm : ‖reciprocalMean q (j*u)‖ ≤ (q:ℝ)⁻¹ * coeff q j := by
    have h := sum_reciprocalPhase_eq_kloostermanUnitSum q (j*u) 0
    simp only [zero_mul,AddChar.map_zero_eq_one,one_mul] at h
    rw [reciprocalMean,norm_mul,norm_inv,Complex.norm_natCast,h]
    exact mul_le_mul_of_nonneg_left (k_bound _ hu _) (by positivity)
  have he : ∑ i ∈ range K, reciprocalPhase q (j*u) (x+i) =
      centeredIntervalSum q (j*u) x K + (K:ℂ) * reciprocalMean q (j*u) := by
    simp only [centeredIntervalSum,centeredReciprocalPhase,sum_sub_distrib,
      sum_const,card_range,nsmul_eq_mul,sub_add_cancel]
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  exact (add_le_add hc (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg K))).trans
    (by apply le_of_eq; ring)

/-- Completion on a progression, including nonprimitive frequencies and arbitrary length.
The zero Fourier mode costs only K/q. -/
theorem progression (j : ℤ) {u : ZMod q} (hu : IsUnit u) (x d K : ℕ)
    (hd : d.Coprime q) :
    ‖∑ i ∈ range K, reciprocalPhase q (j*u) (↑(x + i*d : ℕ))‖ ≤
      coeff q j * (1 + Real.log q + K / (q:ℝ)) := by
  have hd' := (isUnit_iff_coprime _ _).mpr hd
  refine le_of_eq_of_le (congrArg norm ?_)
    (reciprocal_interval j (hu.mul (unit_inv hd')) ((d:ZMod q)⁻¹*x) K)
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← scale_recip _ _ _ hd',mul_add,← mul_assoc,mul_inv_of_unit _ hd',
    one_mul,Nat.cast_add,Nat.cast_mul,mul_comm (d:ZMod q)]
