module

public import FreeNumerator.AP
public import FreeNumerator.Mobius
public import FreeNumerator.Reciprocal

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open RML.ExpSum.Weil ArithmeticFunction
open scoped Moebius
variable {C D w d a n u : ℕ} {S : Finset ℕ}

namespace Kl
variable [NeZero a] {v : ZMod a}

theorem ap_sieved (hS : AP S D) (hd : 0 < D) (hu : 0 < u)
    (hD : D.Coprime a) (hu' : u.Coprime a) (j : ℤ) (hv : IsUnit v) :
    ‖∑ b ∈ S with b.Coprime u, reciprocalPhase a (j*v) b‖ ≤
      (u.divisors.card : ℝ) * (coeff a j * (1 + Real.log a + S.card / (a:ℝ))) := by
  rw [sieve_identity hu]
  refine (norm_sum_le _ _).trans (sum_pos_bound ?_)
  intro d h
  have hd' := Nat.pos_of_mem_divisors h
  have hda := hu'.of_dvd_left (Nat.dvd_of_mem_divisors h)
  obtain ⟨x,hx⟩ := (hS.divisible d).sum (Nat.lcm_pos hd hd')
    (fun b => reciprocalPhase a (j*v) b)
  rw [norm_mul,hx]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans ?_
  refine (progression j hv x _ _ (lcm_cop hD hda)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr <| card_filter_le ..) (by positivity)) _)
      (coeff_nonneg ..)

/-- Completion on a class where the shared part of the phase is constant. -/
theorem one_class (hS : AP S D) (hd : 0 < D) (hu : 0 < u)
    (hD : D.Coprime a) (hu' : u.Coprime a) (j : ℤ) (hv : IsUnit v)
    (f : ℕ → ℂ) (he : ∀ x ∈ S, ∀ b ∈ S, f x = f b) (hf : ∀ b ∈ S, ‖f b‖ ≤ 1) :
    ‖∑ b ∈ S with b.Coprime u, f b * reciprocalPhase a (j*v) b‖ ≤
      (u.divisors.card : ℝ) * (coeff a j * (1 + Real.log a + S.card / (a:ℝ))) := by
  refine le_trans ?_ (ap_sieved hS hd hu hD hu' j hv)
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have hh : ∑ b ∈ S with b.Coprime u, f b * reciprocalPhase a (j*v) b =
      f x * ∑ b ∈ S with b.Coprime u, reciprocalPhase a (j*v) b := by
    rw [mul_sum]
    exact sum_congr rfl fun b hb => congrArg (· * _) (he b (mem_filter.mp hb).1 x hx)
  rw [hh,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _ hx)

end Kl

structure Slices (S : Finset ℕ) (C w : ℕ) (f : ℕ → ℂ) : Prop where
  same : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD C]
  between : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → x ≡ z [MOD C*w] → z ∈ S
  const : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD C*w] → f x = f y
  norm : ∀ b ∈ S, ‖f b‖ ≤ 1

variable {f : ℕ → ℂ} (h : Slices S C w f)
include h

theorem Slices.ap (k : ℕ) : AP (S.filter fun x => x%(C*w) = k) (C*w) := by
  constructor
  · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx y hy z h1 h2 hz
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h.between _ hx _ (mem_filter.mp hy).1 _ h1 h2 hz,
      Eq.trans (Eq.symm hz) he⟩

open Kl

/-- Uniform completion cost. The cardinality term is summed before estimating
the number of residue classes. -/
theorem Slices.sum [NeZero a] (hc : 0 < C) (hw : 0 < w) (hu : 0 < u)
    (hD : (C*w).Coprime a) (hu' : u.Coprime a) (j : ℤ) {v : ZMod a} (hv : IsUnit v) :
    ‖∑ b ∈ S with b.Coprime u, f b * reciprocalPhase a (j*v) b‖ ≤
      u.divisors.card * (coeff a j * (w * (1 + Real.log a) + S.card / (a:ℝ))) := by
  let T := S.image (fun x => x%(C*w))
  let R (k : ℕ) := S.filter fun x => x%(C*w) = k
  let g (x : ℕ) := f x * reciprocalPhase a (j*v) x
  have hm : ∀ i ∈ S, i % (C*w) ∈ T := fun i hi => mem_image_of_mem _ hi
  have hs : ∑ b ∈ S with b.Coprime u, g b =
      ∑ k ∈ T, ∑ b ∈ R k with b.Coprime u, g b := by
    simp only [sum_filter (fun b : ℕ => b.Coprime u), R]
    exact (sum_fiberwise_of_maps_to (g := fun b => b%(C*w)) hm
      (fun b => if b.Coprime u then g b else 0)).symm
  have hT : (T.card : ℝ) ≤ w := Nat.cast_le.mpr (lift_card hc hw h.same)
  have he : (∑ k ∈ T, (R k).card : ℝ) = S.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := S) (t := T)
      (f := fun b => b%(C*w)) (fun i hi => hm i hi)).symm
  change ‖∑ b ∈ S with b.Coprime u, g b‖ ≤ _
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ T, (u.divisors.card : ℝ) *
        (coeff a j * (1 + Real.log a + (R k).card / (a:ℝ))) := by
      apply sum_le_sum
      intro k _
      exact one_class (h.ap k) (Nat.mul_pos hc hw) hu hD hu' j hv f
        (fun x hx y hy => h.const _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
          ((h.ap k).same x hx y hy)) (fun b hb => h.norm _ (mem_filter.mp hb).1)
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum,sum_add_distrib,← sum_div,he,sum_const,nsmul_eq_mul]
      have hlog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (NeZero.pos a))
      have hc0 := coeff_nonneg a j
      gcongr
