module

public import FreeNumerator.Basic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {i j k : ℕ} {X : ℝ}

/-- A finite substitute for the Euler product of the primes shared by two moduli.
After stripping kth powers, every remaining prime power divides i^k. -/
theorem power_strip (hk : k ≠ 0) (hj : j ≠ 0) (hs : j.primeFactors ⊆ i.primeFactors) :
    ∃ b d : ℕ, d ∣ i ^ k ∧ j = b ^ k * d := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ^ k ∣ j
    · obtain ⟨p,hp,hpj⟩ := h
      have hh := Nat.div_lt_self (Nat.pos_of_ne_zero hj) (one_lt_pow₀ hp.one_lt hk)
      have hd : 0 < j / p ^ k :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hpj) (by exact pow_pos hp.pos _)
      obtain ⟨b,d,hi,he⟩ := ih (j / p ^ k) hh hd.ne'
        (Subset.trans (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpj) hj) hs)
      exact ⟨p*b,d,hi,by rw [mul_pow,mul_assoc,← he,Nat.mul_div_cancel' hpj]⟩
    refine ⟨1,j,?_,by simp⟩
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hd
    by_cases h0 : r = 0
    · simp [h0]
    have hlt : r < k := lt_of_not_ge fun hkr => h ⟨p,hp,(pow_dvd_pow p hkr).trans hd⟩
    have hpi := (Nat.mem_primeFactors.mp (hs (Nat.mem_primeFactors.mpr
      ⟨hp,(dvd_pow_self p h0).trans hd,hj⟩))).2.1
    exact (pow_dvd_pow p hlt.le).trans (pow_dvd_pow_of_dvd hpi _)

/-- Count all positive integers in a box supported on the prime set of one integer. -/
theorem smooth_card (hi : i ≠ 0) (hx : 0 ≤ X) (hk : k ≠ 0)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j ∧ (j : ℝ) ≤ X ∧ j.primeFactors ⊆ i.primeFactors) :
    (s.card : ℝ) ≤ X ^ (k : ℝ)⁻¹ * (i ^ k).divisors.card := by
  let Y := X ^ (k : ℝ)⁻¹
  have hh : s ⊆ ((Ioc 0 ⌊Y⌋₊) ×ˢ (i^k).divisors).image
      (fun p : ℕ × ℕ => p.1 ^ k * p.2) := by
    intro j hj
    obtain ⟨hj,hxj,hij⟩ := hs j hj
    obtain ⟨b,d,hd,he⟩ := power_strip hk hj.ne' hij
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h,hk] at he; omega
    have hb' : (b : ℝ) ≤ Y := by
      unfold Y
      rw [Real.le_rpow_inv_iff_of_pos (by positivity) hx
        (by exact_mod_cast Nat.pos_of_ne_zero hk : (0:ℝ) < k),Real.rpow_natCast]
      exact le_trans (by exact_mod_cast Nat.le_of_dvd hj (show b^k ∣ j by rw [he]; exact dvd_mul_right ..)) hxj
    exact mem_image.mpr ⟨(b,d),mem_product.mpr
      ⟨mem_Ioc.mpr ⟨hb,Nat.le_floor hb'⟩, Nat.mem_divisors.mpr ⟨hd,pow_ne_zero _ hi⟩⟩,he.symm⟩
  have hc := (card_le_card hh).trans card_image_le
  rw [card_product,Nat.card_Ioc,Nat.sub_zero] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold Y; positivity)) (by positivity)
