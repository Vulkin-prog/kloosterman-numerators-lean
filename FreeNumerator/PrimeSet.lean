module

public import FreeNumerator.Amplify
public import Mathlib.NumberTheory.Chebyshev

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


open Chebyshev

def pool (U : ℝ) := Nat.primesLE ⌊64*U⌋₊ \ Nat.primesLE ⌊U⌋₊

lemma pool_amp (hh : 1 ≤ H) (hu : H ≤ U) : Amplifier (pool U) H U := by
  have hp := zero_le_one.trans (hh.trans hu)
  refine ⟨⟨hh,hu⟩,fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1,?_,?_⟩
  · intro u hm
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
    apply lt_of_le_of_lt hu
    exact lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr
      ⟨Nat.le_floor h,Nat.prime_of_mem_primesLE hm⟩)
  · intro u hm
    exact (Nat.le_floor_iff (by positivity)).mp <|
      Nat.le_of_mem_primesLE (mem_sdiff.mp hm).1

lemma upper_pi (hu : 1 < U) : (⌊U⌋₊.primeCounting:ℝ) * log U ≤ 8*U := by
  have hp : 0 < U := zero_lt_one.trans hu
  have hl := log_pos hu
  have hh := pi_le_log4_mul_div hu
  rw [log_sqrt hp.le,div_div_eq_mul_div] at hh
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : log U ≤ 2*√U := by
    have := log_le_sub_one_of_pos (show 0 < √U by positivity)
    rw [log_sqrt hp.le] at this
    linarith
  refine (mul_le_mul_of_nonneg_right hh hl.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  nlinarith [mul_le_mul_of_nonneg_right h4 hp.le,
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg U),sq_sqrt hp.le]

lemma lower_pi (hu : 64 ≤ U) :
    12*U ≤ (⌊64*U⌋₊.primeCounting:ℝ) * log U := by
  have hp : 1 < U := by linarith
  have hu' := zero_lt_one.trans hp
  have hn : (63:ℝ)*U ≤ ⌊64*U⌋₊ := by linarith [Nat.lt_floor_add_one (64*U)]
  have hn' : 4 ≤ ⌊64*U⌋₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌊64*U⌋₊)
  have he := pi_ge_of_four_le hn'
  have hl : 0 < log (⌊64*U⌋₊:ℝ) := log_pos (by linarith)
  have hu2 : log (⌊64*U⌋₊:ℝ) ≤ 2*log U := by
    rw [← Nat.cast_ofNat (n := 2),← log_pow]
    exact log_le_log (by linarith) ((Nat.floor_le (by positivity)).trans (by nlinarith))
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at h; linarith
  have hf := (div_le_iff₀ hl).mp he
  nlinarith [mul_le_mul_of_nonneg_left hu2
    (Nat.cast_nonneg (α := ℝ) ⌊64*U⌋₊.primeCounting),
    mul_le_mul hn h2 (by norm_num) (Nat.cast_nonneg _)]

theorem pool_card (hu : 64 ≤ U) : 4*U ≤ ((pool U).card:ℝ) * log U := by
  have hs : Nat.primesLE ⌊U⌋₊ ⊆ Nat.primesLE ⌊64*U⌋₊ := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by linarith)),hp⟩
  rw [pool,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  linarith [upper_pi (show 1 < U by linarith),lower_pi hu]

theorem enough (hL : Scale X L) (hu : L^2 ≤ U) (hx : U ≤ X) (hn : 0 < n)
    (hn' : (n : ℝ) ≤ X) : U ≤ L * (primes (pool U) n).card := by
  have hh := hL.large
  have hu1 : 64 ≤ U := by norm_num at hh; nlinarith
  have hP := pool_amp (H := 1) le_rfl (by linarith : 1 ≤ U)
  have hsub : (pool U).filter (fun u => ¬n.Coprime u) ⊆ n.divisors := by
    intro u hu
    obtain ⟨hu,hnc⟩ := mem_filter.mp hu
    exact Nat.mem_divisors.mpr ⟨of_not_not fun h =>
      hnc ((hP.prime _ hu).coprime_iff_not_dvd.mpr h).symm,hn.ne'⟩
  have hv := (Nat.cast_le.mpr <| card_le_card hsub).trans (hL.divisors hn')
  have hc : ((pool U).card:ℝ) ≤ (primes (pool U) n).card + L :=
    count_or (n.Coprime ·) le_rfl hv
  have hl := (log_le_log (by linarith) hx).trans hL.log
  have h := (pool_card hu1).trans <| mul_le_mul hc hl
    (Real.log_pos (by linarith)).le (by positivity)
  nlinarith

