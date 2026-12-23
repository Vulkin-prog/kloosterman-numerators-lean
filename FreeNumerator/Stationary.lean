module

public import FreeNumerator.DoubleRoots
public import FreeNumerator.Quadratic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod

variable {m q n r p k : ℕ} [NeZero q]

/-- Divide a congruence by a known factor of the modulus. -/
theorem cancel_factor (hd : m ∣ q) (hq : q = n*m) {x : ZMod q}
    (hx : (n : ZMod q) * x = 0) : castHom hd (ZMod m) x = 0 := by
  have hn : n ≠ 0 := fun h => (NeZero.ne q) (hq.trans (by rw [h,zero_mul]))
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,hq,
    Nat.cast_mul,mul_dvd_mul_iff_left (by exact_mod_cast hn : (n:ℤ) ≠ 0)] at hx
  rwa [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]

def wave (m : ℕ) (a b : ZMod q) (x : (ZMod q)ˣ) :=
  quadratic ((m : ZMod q) * (b*(x : ZMod q) - a*(↑x⁻¹ : ZMod q))) ((m : ZMod q)^2 * (a*(↑x⁻¹ : ZMod q)))

theorem vanish_off_roots (h : q = m^2*r) (hd : m ∣ q) (a b : ZMod q) (x : (ZMod q)ˣ)
    (hx : wave m a b x ≠ 0) :
    castHom hd (ZMod m) b * (castHom hd (ZMod m) (x : ZMod q))^2 = castHom hd (ZMod m) a := by
  have h0 : (m : ZMod q)^2 * (r : ZMod q) = 0 := by
    rw [← Nat.cast_pow,← Nat.cast_mul,← h, ZMod.natCast_self]
  have hw : (m : ZMod q) * (b*(x : ZMod q) - a*(↑x⁻¹ : ZMod q)) * (r : ZMod q) = 0 :=
    critical (a := (m : ZMod q) * (b*(x : ZMod q) - a*(↑x⁻¹ : ZMod q))) (b := (m : ZMod q)^2 * (a*(↑x⁻¹ : ZMod q))) hx (by
      rw [mul_right_comm,h0,zero_mul])
  have he : (((m*r : ℕ) : ZMod q)) * (b*(x : ZMod q)^2 - a) = 0 := by
    have hu : (↑x⁻¹ : ZMod q) * x = 1 := x.inv_val
    rw [Nat.cast_mul]
    linear_combination (x : ZMod q)*hw + ((m:ZMod q)*r*a)*hu
  have eh : q = (m*r)*m := by rw [h]; ring
  simpa only [map_sub,map_mul,map_pow,sub_eq_zero] using cancel_factor hd eh he

theorem wave_bound_sq (hp : p.Prime) (hm : m = p^k) (hd : r ∣ m) (h : q = m^2*r) (a b : ZMod q) (ha : IsUnit a) (x : (ZMod q)ˣ) :
    ‖wave m a b x‖^2 * (r : ℝ) ≤ rootScale p*(q:ℝ)^2 := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (hd.trans hm.dvd)
  have hr : r ∣ q := h ▸ dvd_mul_left _ _
  let S := univ.filter (fun z : ZMod q => 2 * ((m:ZMod q)^2 * (a*(↑x⁻¹ : ZMod q))) * z = 0)
  have hc : (S.card : ℝ) * r ≤ rootScale p * (q:ℝ) := by
    refine count_mul (rootScale_pos p) S id Function.injective_id hr 0 ?_
    intro z hz
    have hz' := (mem_filter.mp hz).2
    have hh : (((m^2 : ℕ) : ZMod q)) * (2*z) = 0 := by
      apply (ha.mul (x⁻¹).isUnit).mul_left_cancel
      rw [mul_zero,Nat.cast_pow]
      exact (by ring : a * (↑x⁻¹ : ZMod q) * ((m:ZMod q)^2 * (2*z)) =
        2*((m:ZMod q)^2 * (a*(↑x⁻¹ : ZMod q))) * z).trans hz'
    have hc := cancel_factor hr h hh
    change (rootScale p:ZMod r) * (z.val : ZMod r) = 0
    rw [← map_natCast (castHom hr (ZMod r)) z.val,natCast_zmod_val]
    rw [← mul_zero (rootScale p:ZMod r)]
    apply cancel_two hp hj
    simpa only [map_mul,map_ofNat,mul_zero] using hc
  unfold wave
  refine le_trans (mul_le_mul_of_nonneg_right (quadratic_sq _ _) (Nat.cast_nonneg r)) ?_
  change ((S.card : ℝ)*q)*r ≤ _
  rw [mul_right_comm,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)
