module

public import FreeNumerator.Stationary
public import rml.weil

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod RML.ExpSum.Weil

variable {m q n r p k : ℕ} [NeZero q]

def multiplier (t : ZMod q) (ht : t^3 = 0) : (ZMod q)ˣ where
  val := 1+t
  inv := 1-t+t^2
  val_inv := by linear_combination ht
  inv_val := by linear_combination ht

def term (a b : ZMod q) (x : (ZMod q)ˣ) :=
  stdAddChar (b*(x : ZMod q) + a*(↑x⁻¹ : ZMod q))

theorem average (h : q ∣ m^3) (a b : ZMod q) :
    (q : ℂ) * kloostermanUnitSum q a b =
      ∑ x : (ZMod q)ˣ, term a b x * wave m a b x := by
  have hh (z : ZMod q) : ((m : ZMod q)*z)^3 = 0 := by
    rw [mul_pow,← Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]
  let u (z : ZMod q) := multiplier _ (hh z)
  have he (z : ZMod q) (x : (ZMod q)ˣ) :
      term a b (u z * x) = term a b x * stdAddChar
        ((m : ZMod q) * (b*(x : ZMod q) - a*(↑x⁻¹ : ZMod q)) * z +
          (m : ZMod q)^2 * (a*(↑x⁻¹ : ZMod q)) * z^2) := by
    unfold term
    rw [← AddChar.map_add_eq_mul,Units.val_mul,mul_inv_rev,Units.val_mul]
    congr 1
    change b * ((1+(m:ZMod q)*z)*(x:ZMod q)) +
      a * ((↑x⁻¹:ZMod q)*(1-(m:ZMod q)*z+((m:ZMod q)*z)^2)) = _
    ring
  calc
    _ = ∑ _ : ZMod q, ∑ x : (ZMod q)ˣ, term a b x := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; rfl
    _ = ∑ z : ZMod q, ∑ x : (ZMod q)ˣ, term a b (u z * x) := by
      exact sum_congr rfl fun z _ => (Equiv.sum_comp (Equiv.mulLeft (u z)) (term a b)).symm
    _ = _ := by
      rw [sum_comm]
      simp only [he,wave,quadratic,mul_sum]

theorem reciprocal_prime_power (hp : p.Prime) (hm : m = p^k) (hq : q = m^2*r) (hr : r ∣ m)
    (a b : ZMod q) (ha : IsUnit a) {C : ℝ} (hc : 0 ≤ C)
    (hc' : (2 * (rootScale p:ℝ))^2 * rootScale p ≤ C^2) :
    ‖kloostermanUnitSum q a b‖ ≤ C * Real.sqrt q := by
  have hq0 : 0 < q := NeZero.pos _
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun he => hq0.ne' (by rw [hq,he,mul_zero])
  have hm0 : 0 < m := hm.symm ▸ pow_pos hp.pos _
  have hd : m ∣ q := by rw [hq]; exact dvd_mul_of_dvd_left (dvd_pow_self m (by decide)) _
  have hh : q ∣ m^3 := by rw [hq,pow_succ m 2]; exact mul_dvd_mul dvd_rfl hr
  let T := univ.filter (fun x : (ZMod q)ˣ => wave m a b x ≠ 0)
  have ht := count_roots hp hm hd T _ _ (ha.map (castHom hd (ZMod m)))
    fun x hx => vanish_off_roots hq hd a b x (mem_filter.mp hx).2
  have hs : (q : ℝ)*‖kloostermanUnitSum q a b‖ ≤ ∑ x ∈ T, ‖wave m a b x‖ := by
    have hc := norm_sum_le (univ : Finset (ZMod q)ˣ) (fun x => term a b x * wave m a b x)
    rw [← average hh,norm_mul,Complex.norm_natCast] at hc
    simp only [term,norm_mul,AddChar.norm_apply,one_mul] at hc
    refine hc.trans (le_of_eq ?_)
    exact (sum_subset (filter_subset _ _) fun i hi hu =>
      norm_eq_zero.mpr (not_not.mp (fun h => hu (mem_filter.mpr ⟨hi,h⟩)))).symm
  have hqR : 0 < (q:ℝ) := by positivity
  have eq : (m:ℝ)^2 * r = q := by exact_mod_cast hq.symm
  have h2 : ((q:ℝ)*‖kloostermanUnitSum q a b‖)^2 * (m:ℝ)^2 * r ≤ C^2 * (q:ℝ)^4 := by
    have cs := (pow_le_pow_left₀ (by positivity) hs 2).trans sum_sq_bound
    calc
      _ ≤ ((T.card : ℝ) * (∑ x ∈ T, ‖wave m a b x‖^2)) * (m:ℝ)^2 * r := by gcongr
      _ = T.card * (m:ℝ)^2 * ∑ x ∈ T, ‖wave m a b x‖^2 * (r:ℝ) := by rw [← sum_mul]; ring
      _ ≤ T.card * (m:ℝ)^2 * (T.card * (rootScale p*(q:ℝ)^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_pos_bound (fun x _ => wave_bound_sq hp hm hr hq a b ha x)
      _ = ((T.card : ℝ)*m)^2 * (rootScale p*(q:ℝ)^2) := by ring
      _ ≤ ((2 * rootScale p)*(q:ℝ))^2 * (rootScale p*(q:ℝ)^2) := by gcongr
      _ = (2 * (rootScale p:ℝ))^2 * rootScale p * (q:ℝ)^4 := by ring
      _ ≤ C^2 * (q:ℝ)^4 := by gcongr
  rw [mul_assoc _ ((m:ℝ)^2),eq,mul_pow] at h2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hqR.le]
  apply le_of_mul_le_mul_left _ (pow_pos hqR 3)
  linarith
