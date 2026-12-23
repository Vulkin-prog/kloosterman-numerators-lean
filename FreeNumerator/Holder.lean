module

public import FreeNumerator.Sites

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Sample
variable {ι : Type*} {s : Finset ι}

theorem sum_four {f : ι → ℝ} :
    (∑ i ∈ s, f i)^4 ≤ (s.card : ℝ)^3 * ∑ i ∈ s, f i ^ 4 := by
  calc
    _ = ((∑ i ∈ s, f i)^2)^2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) sum_sq_bound _
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ i ∈ s, (f i ^ 2)^2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left sum_sq_bound (by positivity)
    _ = _ := by simp_rw [← pow_mul]; ring

theorem weighted_four (p f d m : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (h : ∀ i ∈ s, f i ^ 4 ≤ C * d i * m i) :
    (∑ i ∈ s, p i * f i)^4 ≤ (∑ i ∈ s, p i ^ 2)^2 * (∑ i ∈ s, d i) *
      (C * ∑ i ∈ s, m i) := by
  have hh : (∑ i ∈ s, f i ^ 2)^2 ≤ (∑ i ∈ s, d i) * ∑ i ∈ s, C * m i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ hd (fun i hi => mul_nonneg hc (hm i hi)) fun i hi => by
      rw [← pow_mul,mul_left_comm,← mul_assoc]
      exact h i hi
  rw [← mul_sum] at hh
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul, mul_assoc (_^2)]
  refine (pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq _ _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

namespace Sample
variable {a b : ℕ} {S : Finset Tr} {U H R B : ℝ} {Y : ι → Rows} {Z : Finset ι}

def inner (S : Finset Tr) (Y : ι → Rows) (H : ℝ) (a b : ℕ)
    (c : ZMod b) (k : ℤ) (z : ℕ → ι) :=
  ∑ i ∈ freqs H, ‖poly S ((Y (z i) a).entry b) (alpha c a k i)‖

theorem sum_sample (hw : Window S U H R) (hb : b ∈ box B) (hb' : 0 < B)
    (ha : a.Coprime b) (c : ZMod b) (k : ℤ) (z : ℕ → ι) (hz : ∀ i ∈ freqs H, z i ∈ Z) :
    (∑ i ∈ freqs H, ‖poly S ((Y (z i) a).entry b) (alpha c a k i)‖^4) ≤
      116*R*D B H R c a * allMoment Z S Y R a b := by
  have hd := crowd (pos_box hb) (le_box hb'.le hb) ha hw.rpos hw.hpos.le c k
  have hu := alpha_grid (pos_box hb) c a k
  have hh (j : ι) := fourth hw (pos_box hb) (fun i _ => hu i) (Dpos ..) hd ((Y j a).entry b)
  rw [allMoment,mul_sum]
  refine le_trans ?_ (sum_le_sum (fun j (_ : j ∈ Z) => hh j))
  rw [sum_comm]
  exact sum_le_sum fun i hi => single_le_sum
    (f := fun j => ‖poly S ((Y j a).entry b) (alpha c a k i)‖^4)
    (fun _ _ => by positivity) (hz i hi)

theorem inner_power (hw : Window S U H R) (hb : b ∈ box B) (hb' : 0 < B)
    (c : ZMod b) (k : ℤ) (z : ℕ → ι) (hz : ∀ i ∈ freqs H, z i ∈ Z) :
    (inner S Y H a b c k z)^4 ≤ 928*H^3*R * D B H R c a * allMoment Z S Y R a b := by
  have hD := Dpos B H R c a
  have hm := allMoment_nn Z S Y R a b
  have hh := hw.hpos; have hr := hw.rpos
  by_cases ha : a.Coprime b
  · refine (sum_four (s := freqs H)).trans <| le_trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (card_freq hw.range.1) 3)
      (sum_sample (Y := Y) hw hb hb' ha c k z hz) (by positivity) (by positivity))
      (by apply le_of_eq; ring)
  · have he (j : ι) (t : Tr) : (Y j a).entry b t = 0 :=
      Row.entry_off fun e => ha e.2.1.symm
    simp only [inner,poly,he,zero_mul,sum_const_zero,norm_zero,zero_pow (by decide : 4 ≠ 0)]
    positivity
