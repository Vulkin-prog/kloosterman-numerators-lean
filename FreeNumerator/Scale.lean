module

public import FreeNumerator.Smooth
public import PaperP1.Arithmetic.DivisorSubpolynomial

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {X Y L ε : ℝ} {a b k : ℕ}

/-- A common *finite* allowance for the elementary losses in §§4–10.
The exponent 256 is only a height bound on the auxiliary integers. -/
structure Scale (X L : ℝ) : Prop where
  base : 2 ≤ X
  large : 2^20 ≤ L
  log : Real.log X ≤ L
  tau : ∀ {a : ℕ}, (a : ℝ) ≤ X^256 → (a.divisors.card : ℝ) ≤ L
  smooth : ∀ {i : ℕ}, i ≠ 0 → (i : ℝ) ≤ X → ∀ s : Finset ℕ,
    (∀ j ∈ s, 0 < j ∧ (j : ℝ) ≤ X ∧ j.primeFactors ⊆ i.primeFactors) →
      (s.card : ℝ) ≤ L

namespace Scale

theorem one (h : Scale X L) : 1 ≤ L := le_trans (by norm_num) h.large
theorem pos (h : Scale X L) : 0 < L := zero_lt_one.trans_le h.one
theorem xpos (h : Scale X L) : 0 < X := lt_of_lt_of_le (by norm_num) h.base
theorem xone (h : Scale X L) : 1 ≤ X := le_trans (by norm_num) h.base

theorem divisors (h : Scale X L) (ha : (a : ℝ) ≤ X) :
    (a.divisors.card : ℝ) ≤ L :=
  h.tau (ha.trans (le_self_pow₀ h.xone (by decide)))

theorem mono (h : Scale X L) (hy : 2 ≤ Y) (hyx : Y ≤ X) : Scale Y L := by
  have hp : 0 < Y := by linarith
  refine ⟨hy,h.large,(Real.log_le_log hp hyx).trans h.log,fun {a} ha =>
    h.tau (ha.trans (by gcongr)),?_⟩
  exact fun {_} hi hi' s hs => h.smooth hi (hi'.trans hyx) s fun j hj =>
    ⟨(hs j hj).1,(hs j hj).2.1.trans hyx,(hs j hj).2.2⟩

theorem increase (h : Scale X L) (hl : L ≤ Y) : Scale X Y :=
  ⟨h.base,h.large.trans hl,h.log.trans hl,fun {_} ha => (h.tau ha).trans hl,
    fun {_} hi hi' s hs => (h.smooth hi hi' s hs).trans hl⟩

/-- Uniform in the height, including bounded dyads. -/
theorem exists_mul (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X → Scale X (C * X ^ ε) := by
  let δ := ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt δ⁻¹
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : k ≠ 0 := by exact_mod_cast hk'.ne'
  obtain ⟨m,hm⟩ := PaperP1.DivisorSubpolynomial.card_divisors_le_rpow_eventually
    (max k 256) δ hd
  let C := (m + 2 : ℝ) ^ δ
  have hC : 1 ≤ C := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) hd.le
  let D := max (max (2^20 : ℝ) C) ε⁻¹
  have hCD : C ≤ D := (le_max_right ..).trans (le_max_left ..)
  refine ⟨D,hC.trans hCD,?_⟩
  intro X hx
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hDX : D ≤ D * X ^ ε :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx1 he.le)
  let M := ⌊X⌋₊ + 1 + m
  have hmM : m ≤ M := Nat.le_add_left _ _
  have hxM : X ≤ (M : ℝ) := by
    unfold M; push_cast; linarith [Nat.lt_floor_add_one X,Nat.cast_nonneg (α := ℝ) m]
  have hMX : (M : ℝ) ≤ (m + 2 : ℝ) * X := by
    unfold M; push_cast; nlinarith [Nat.floor_le hx0.le,Nat.cast_nonneg (α := ℝ) m]
  have ht (a : ℕ) (ha : (a : ℝ) ≤ X ^ max k 256) : (a.divisors.card : ℝ) ≤ D * X ^ δ := by
    have hh : (a : ℝ) ≤ (M : ℝ) ^ max k 256 := ha.trans (by gcongr)
    refine (hm M hmM a (by exact_mod_cast hh)).trans ?_
    have hl := Real.rpow_le_rpow (Nat.cast_nonneg M) hMX hd.le
    rw [Real.mul_rpow (by positivity) hx0.le] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  refine ⟨hx,le_trans ((le_max_left _ C).trans (le_max_left ..)) hDX,?_,?_,?_⟩
  · rw [mul_comm]
    refine (Real.log_le_rpow_div hx0.le he).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
  · intro a ha
    refine (ht a (ha.trans (pow_le_pow_right₀ hx1 (le_max_right ..)))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
      (show δ ≤ ε by unfold δ; linarith)) (by linarith)
  · intro i hi hix s hs
    have hh : ((i ^ k : ℕ) : ℝ) ≤ X ^ max k 256 := by
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) hix k).trans (pow_le_pow_right₀ hx1 (le_max_left ..))
    have hiδ : (k : ℝ)⁻¹ ≤ δ := (inv_le_comm₀ hk' hd).mpr hk.le
    refine (smooth_card hi hx0.le hk0 s hs).trans ?_
    calc
      _ ≤ X ^ δ * (D * X ^ δ) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hx1 hiδ) (ht _ hh) (by positivity) (by positivity)
      _ = D * X ^ ε := by
        rw [mul_left_comm,← Real.rpow_add hx0,show δ + δ = ε by unfold δ; ring]

theorem absorb (k : ℕ) (he : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
    ∃ L, Scale X L ∧ L^k ≤ C * X ^ ε := by
  let δ := ε / (k + 1 : ℝ)
  obtain ⟨C,hC,h⟩ := exists_mul (ε := δ) (by unfold δ; positivity)
  refine ⟨C^k,one_le_pow₀ hC,fun X hx => ⟨_,h X hx,?_⟩⟩
  have h0 : 0 < X := by linarith
  rw [mul_pow,← Real.rpow_mul_natCast h0.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    (pow_nonneg (by linarith) _)
  have heq : δ * (k + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [show 0 < δ by unfold δ; positivity]

end Scale
