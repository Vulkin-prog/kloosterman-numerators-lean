module

public import FreeNumerator.Induced
import Mathlib.NumberTheory.LSeries.Nonvanishing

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


def shortGauss (ψ : DC f) (q : ℕ) :=
  ∑ n ∈ range q, ch q n * ψ n

theorem short_primitive [NeZero f] (ψ : DC f) :
    shortGauss ψ f = gaussSum ψ stdAddChar := by
  rw [shortGauss,← sum_val,gaussSum]
  simp_rw [natCast_zmod_val,ch_std]
  exact sum_congr rfl fun _ _ => mul_comm ..

/-- A nontrivial translation by the period of the character kills the sum. -/
theorem short_vanish (hq : 0 < q) (hf : f ∣ q) (hne : q ≠ f) (ψ : DC f) :
    shortGauss ψ q = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  let G (x : ZMod q) := ch q x * ψ (castHom hf (ZMod f) x)
  have he : shortGauss ψ q = ∑ x : ZMod q, G x := by
    rw [shortGauss,← sum_val]
    refine sum_congr rfl fun x _ => ?_
    unfold G
    rw [← map_natCast (castHom hf (ZMod f)) x.val,natCast_zmod_val]
  have hu : ch q f ≠ 1 := by
    rw [ch_std,Ne, char_zero_iff, natCast_eq_zero_iff]
    exact fun h => hne (Nat.dvd_antisymm h hf)
  rw [he]
  have hx : ∑ x : ZMod q, G x = ch q f * ∑ x : ZMod q, G x := by
    rw [mul_sum,← Equiv.sum_comp (Equiv.addLeft (f:ZMod q)) G]
    exact sum_congr rfl fun x _ => by
      change G (f+x) = _
      simp only [G,ch_add,map_add,map_natCast,natCast_self,zero_add,mul_assoc]
  exact (mul_eq_zero.mp (show (ch q f-1)*∑ x : ZMod q, G x = 0 by
    rw [sub_mul,one_mul,← hx,sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem shrink_gauss (hq : 0 < q) (hg : g ∣ q) (ψ : DC f) :
    ∑ n ∈ range q with g ∣ n, ch q n * ψ n = ψ g * shortGauss ψ (q/g) := by
  rw [sum_multiples_range hq hg,shortGauss,mul_sum]
  have hp := Nat.pos_of_dvd_of_pos hg hq
  have he (n : ℕ) : ch q ((g*n:ℕ):ZMod q) = ch (q/g) n := by
    suffices ∀ d : ℕ, ch (g*d) ((g*n:ℕ):ZMod (g*d)) = ch d n from
      (congrArg (fun r => ch r ((g*n:ℕ):ZMod r)) (Nat.mul_div_cancel' hg).symm).trans
        (this (q/g))
    intro d
    by_cases hd : d = 0
    · simp [hd,ch]
    rw [Nat.cast_mul,reduce_ch hp (Nat.pos_of_ne_zero hd),map_natCast]
  exact sum_congr rfl fun n _ => by
    rw [he,Nat.cast_mul,map_mul]; ring

theorem inflated (hq : 0 < q) (hf : f ∣ q) (ψ : DC f) :
    shortGauss (changeLevel hf ψ) q =
      (ArithmeticFunction.moebius (q/f):ℂ) * (ψ (q/f:ℕ) * shortGauss ψ f) := by
  have hf' := Nat.pos_of_dvd_of_pos hf hq
  have hs := Nat.div_pos (Nat.le_of_dvd hq hf) hf'
  change twistI (fun n => ch q n) (range q) (changeLevel hf ψ) = _
  rw [lift_part,sieve_identity hs,sum_eq_single (q/f)]
  · rw [shrink_gauss hq (Nat.div_dvd_of_dvd hf),Nat.div_div_self hf hq.ne']
  · intro g hg he
    have hg' := Nat.dvd_of_mem_divisors hg
    have hd := dvd_trans hg' (Nat.div_dvd_of_dvd hf)
    have hfd : f ∣ q/g := by
      apply Nat.dvd_div_of_mul_dvd
      exact (mul_dvd_mul_right hg' f).trans (by rw [Nat.div_mul_cancel hf])
    have hn : q/g ≠ f := fun h => he (by rw [← h,Nat.div_div_self hd hq.ne'])
    rw [shrink_gauss hq hd,short_vanish
      (Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_mem_divisors hg)) hfd hn,mul_zero,mul_zero]
  · exact fun h => (h (Nat.mem_divisors.mpr ⟨dvd_refl _,hs.ne'⟩)).elim

theorem gauss_cap [NeZero q] (χ : DC q) :
    ‖gaussSum χ stdAddChar‖ ≤ √(χ.conductor:ℝ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hh := inflated (NeZero.pos q) χ.conductor_dvd_level χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter,short_primitive,short_primitive] at hh
  rw [hh,norm_mul,norm_mul,norm_gaussSum_stdAddChar χ.primitiveCharacter_isPrimitive]
  exact (mul_le_of_le_one_left (by positivity) (mu_bound _)).trans
    (mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one ..))
