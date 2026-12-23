module

public import FreeNumerator.Leak

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}


def zeta (c n : ℕ) (χ : DC q) := conj (χ c) * χ n
def chiDelta (F : ℝ) (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) -
    (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c t χ

theorem phi_ne [NeZero q] : (q.totient:ℂ) ≠ 0 :=
  by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'

theorem all_char [NeZero q] (hc : c.Coprime q) (y : ZMod q) :
    ∑ χ : DC q, conj (χ c)*χ y = if y = (c:ZMod q) then (q.totient:ℂ) else 0 := by
  by_cases hy : IsUnit y
  · simpa only [gram,Units.ext_iff,IsUnit.unit_spec,eq_comm] using
      gram_all (unit_nat hc).unit hy.unit
  · have hh : y ≠ (c:ZMod q) := fun h => hy (h.symm ▸ unit_nat hc)
    simp [MulChar.map_nonunit _ hy,hh]

theorem complete [NeZero q] (hc : c.Coprime q) (k n : ℕ) :
    project (univ : Finset (DC q)) (zeta c n) k =
      recPhase q ((c:ZMod q)*k) n := by
  by_cases hn : n.Coprime q
  · rw [recPhase,ite_eq_left hn]
    let x := (c:ZMod q)*(n:ZMod q)⁻¹
    have hu : IsUnit x := (unit_nat hc).mul (unit_inv (unit_nat hn))
    have he (u : (ZMod q)ˣ) : ∑ χ : DC q, zeta c n χ * χ u.val =
        if x = u.val then (q.totient:ℂ) else 0 := by
      have hh : x = u.val ↔ (n:ZMod q) * u.val = c := by
        dsimp only [x]
        rw [mul_comm (n:ZMod q)]
        constructor
        · intro h
          rw [← h,mul_assoc,inv_mul_of_unit _ (unit_nat hn),mul_one]
        · intro h
          rw [← h,mul_assoc,mul_inv_of_unit _ (unit_nat hn),mul_one]
      simp_rw [zeta,mul_assoc,← map_mul,all_char hc,hh]
    simp only [project,coef_units,← mul_div_assoc,← sum_div,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,he,ite_mul,zero_mul]
    rw [sum_units_ite q x (fun y => (q.totient:ℂ)*ch q ((k:ZMod q)*y)),ite_eq_left hu,
      mul_div_cancel_left₀ _ phi_ne]
    congr 1
    unfold x
    ring
  · have ht (χ : DC q) : χ n = 0 := χ.map_nonunit (fun h => hn ((isUnit_iff_coprime ..).mp h))
    simp [project,zeta,ht,recPhase,hn]

theorem invert [NeZero q] (χ : DC q) (m : ℕ) :
    ∑ k ∈ range q, conj (ray q k m)*coef χ k = (q:ℂ) * (χ m / q.totient) := by
  simp only [coef_units,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  have he (u : (ZMod q)ˣ) :
      ∑ k ∈ range q, conj (ray q k m)*(χ u.val * ch q ((k:ZMod q)*u.val)) =
        if (m:ZMod q) = u.val then χ u.val * (q:ℂ) else 0 := by
    simp_rw [mul_left_comm (conj _) (χ _),← mul_sum,orth_ray (NeZero.pos _)]
    simp [eq_comm]
  simp_rw [he]
  rw [sum_units_ite q m (fun x => χ x * (q:ℂ))]
  split
  · ring
  · rename_i h; simp [χ.map_nonunit h]

theorem small_conductor [NeZero q] (F : ℝ) (c m n : ℕ) :
    ∑ k ∈ range q, conj (ray q k m) * project (pool (upto F) q) (zeta c n) k =
      (q:ℂ) * (q.totient:ℂ)⁻¹ *
        ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c (m*n) χ := by
  have he : pool (upto F) q = univ.filter (fun χ : DC q => (χ.conductor:ℝ) ≤ F) := by
    ext χ
    simp only [mem_pool,upto,mem_Ioc,mem_filter,mem_univ,true_and,
      Nat.pos_of_ne_zero χ.conductor_ne_zero,true_and]
    exact Nat.le_floor_iff' χ.conductor_ne_zero
  simp only [project,mul_sum,he]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  simp_rw [mul_left_comm (conj _) (zeta ..),← mul_sum,invert]
  rw [zeta,zeta,Nat.cast_mul,map_mul]
  ring

theorem congruence [NeZero q] (hc : c.Coprime q) (m n : ℕ) :
    ∑ k ∈ range q, conj (ray q k m)*recPhase q ((c:ZMod q)*k) n =
      (q:ℂ) * (if ((m*n:ℕ):ZMod q) = c then 1 else 0) := by
  by_cases hn : n.Coprime q
  · have hh (k : ℕ) : (c:ZMod q)*k*(n:ZMod q)⁻¹ = k*((c:ZMod q)*(n:ZMod q)⁻¹) := by ring
    simp only [recPhase,ite_eq_left hn,hh,orth_ray (NeZero.pos _),eq_inv hn,
      mul_ite,mul_one,mul_zero]
  · have he : ¬((m*n:ℕ):ZMod q) = c := by
      intro h
      exact hn (Nat.coprime_mul_iff_left.mp ((cop_change ((natCast_eq_natCast_iff ..).mp h)).mpr hc)).2
    rw [ite_eq_right he]; simp [recPhase,hn]

def lowSet (D : ℝ) (q : ℕ) := (range q).filter (fun k => (denom q k:ℝ) ≤ D)

theorem discrepancy [NeZero q] (hc : c.Coprime q) (F D : ℝ) (m n : ℕ) :
    (q:ℂ)*(chiDelta F q c (m*n)-upper D q c m n) =
      (∑ k ∈ lowSet D q, conj (ray q k m) * project (univ : Finset (DC q)) (zeta c n) k) -
      ∑ k ∈ range q, conj (ray q k m) * project (pool (upto F) q) (zeta c n) k := by
  have hh (u : ℕ → ℂ) :
      ∑ k ∈ range q, u k - ∑ k ∈ highSet D q, u k = ∑ k ∈ lowSet D q, u k := by
    simp only [lowSet,highSet,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases le_or_gt (denom q k:ℝ) D with h|h
    · simp [h,h.not_gt]
    · simp [h,h.not_ge]
  simp_rw [complete hc]
  rw [← hh,congruence hc,small_conductor,chiDelta,upper]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [mul_sub,mul_inv_cancel_left₀ hq]
  ring
