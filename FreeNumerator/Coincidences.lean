module

public import FreeNumerator.ScalePower
public import FreeNumerator.RootCount

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace List4
variable {U H L X : ℝ} {s : Finset Tr} {P D : ℤ}

structure Feasible (s : Finset Tr) (U H : ℝ) (J : ℕ → ℤ) : Prop where
  range : 1 ≤ H ∧ H ≤ U
  prime : ∀ t ∈ s, t.v.Prime
  large : ∀ t ∈ s, H < (t.v : ℝ)
  small : ∀ t ∈ s, (t.v : ℝ) ≤ 64*U
  freq : ∀ t ∈ s, (t.h : ℝ) ≤ H
  cop : ∀ t ∈ s, ¬(t.v : ℤ) ∣ t.r
  divides : ∀ t ∈ s, t.r ∣ J t.v ∧ J t.v ≠ 0

theorem Feasible.profiles {J : ℕ → ℤ} (h : Feasible s U H J)
    (hL : Scale X L) (hj : ∀ t ∈ s, |(J t.v : ℝ)| ≤ X^256) : Profiles s U H L := by
  refine ⟨⟨h.range.1,h.range.2,hL.one⟩,h.prime,h.large,h.freq,h.cop,?_,?_⟩
  · have hu : 0 < U := zero_lt_one.trans_le (h.range.1.trans h.range.2)
    have hsub : s.image Tr.v ⊆ Ioc 0 ⌊64*U⌋₊ := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      exact mem_Ioc.mpr ⟨(h.prime t ht).pos,Nat.le_floor (h.small _ ht)⟩
    refine (Nat.cast_le.mpr <| card_le_card hsub).trans ?_
    rw [Nat.card_Ioc,Nat.sub_zero]
    exact Nat.floor_le (by positivity)
  · intro p
    by_cases hp : p ∈ s.image Tr.v
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      refine le_trans (Nat.cast_le.mpr <| card_le_card ?_) (card_signs (hL.tau_abs (hj _ ht)))
      intro r hr
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
      obtain ⟨hu,e⟩ := mem_filter.mp hu
      rw [← e]
      exact (mem_signs (h.divides _ hu).2).mpr (h.divides _ hu).1
    · have he : choices s p = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r hr
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
        exact hp (mem_image.mpr ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
      rw [he,card_empty,Nat.cast_zero]; have := hL.pos; positivity

theorem hit_bound (h : Profiles s U H L) (hL : Scale X L)
    (hu : H ≤ X) (hp : |(P : ℝ)| ≤ X) (hd : |(D : ℝ)| ≤ X) (hd' : D ≠ 0)
    {T : Finset List4} (hs : T ⊆ quads (s.filter (admiss P D)))
    (he : ∀ w ∈ T, P * F w + D * G w = 0) :
    (T.card : ℝ) ≤ L^14 * U^2 * H^2 := by
  have hx := hL.xpos
  have hh := hL.base
  have ht (j : ℕ) (hj : j ∈ freqs H) :
      ((D*(P+D*j)).natAbs.divisors.card : ℝ) ≤ L := by
    have hj' := ((mem_freq (zero_le_one.trans h.range.1)).mp hj).trans hu
    apply hL.tau_abs
    push_cast
    rw [abs_mul]
    refine le_trans ?_ (hL.xpow (by decide : 4 ≤ 256))
    have h1 := abs_add_le (P : ℝ) (D * (j : ℝ))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h1
    have h2 : |(P : ℝ) + D * (j : ℝ)| ≤ X + X * X :=
      h1.trans (add_le_add hp (by gcongr))
    calc
      _ ≤ X * (X + X * X) := by gcongr
      _ ≤ X * (X * X * X) := by gcongr; nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hh)]
      _ = _ := by ring
  refine (root_count h hd' ht hs he).trans ?_
  have h0 := hL.pos
  calc
    _ ≤ L^12 * U^2 * H^2 * L^2 :=
      mul_le_mul_of_nonneg_left (hL.factor (by norm_num)) (by positivity)
    _ = _ := by ring

/-- Lists with both coefficients zero are covered by the same count at x=1. -/
theorem flat_bound (h : Profiles s U H L) (hL : Scale X L) (hu : H ≤ X)
    {T : Finset List4} (hs : T ⊆ quads s) (he : ∀ w ∈ T, F w = 0 ∧ G w = 0) :
    (T.card : ℝ) ≤ L^14 * U^2 * H^2 := by
  have h1 : |((1 : ℤ) : ℝ)| ≤ X := by simpa using hL.xone
  refine hit_bound h hL hu h1 h1 one_ne_zero ?_ ?_
  · have hh : s.filter (admiss 1 1) = s := by
      apply filter_true_of_mem
      intro t _
      unfold admiss
      positivity
    rwa [hh]
  · intro w hw
    rw [(he w hw).1,(he w hw).2]; ring

/-- Lemma 5.2. The numerator and denominator need not be relatively prime.
Only the divisor and prime conditions of (5.5) on the support are used. -/
theorem lemma_5_2 (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X U H : ℝ}, 2 ≤ X → H ≤ X →
      ∀ (s : Finset Tr) (J : ℕ → ℤ), Feasible s U H J →
        (∀ t ∈ s, |(J t.v : ℝ)| ≤ X^K) →
      ∀ (P D : ℤ), D ≠ 0 → |(P : ℝ)| ≤ X^K → |(D : ℝ)| ≤ X^K →
      ∀ T : Finset List4,
        (T ⊆ quads (s.filter (admiss P D)) ∧ (∀ w ∈ T, P * F w + D * G w = 0) ∨
         T ⊆ quads s ∧ (∀ w ∈ T, F w = 0 ∧ G w = 0)) →
        (T.card : ℝ) ≤ C * X^ε * U^2 * H^2 := by
  obtain ⟨C,hC,hc⟩ := Scale.stretch (K+1) 14 (by omega) he
  refine ⟨C,hC,?_⟩
  intro X U H hx hu s J hs hj P D hd hp hd' T ht
  obtain ⟨L,hL,hb⟩ := hc X hx
  have hx1 : 1 ≤ X := by linarith
  have hu' := hu.trans (le_self_pow₀ hx1 (by omega : K+1 ≠ 0))
  have hk := pow_le_pow_right₀ hx1 (Nat.le_succ K)
  have hh := hs.profiles hL fun t ht => ((hj t ht).trans hk).trans
    (le_self_pow₀ hL.xone (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (sq_nonneg U)) (sq_nonneg H))
  rcases ht with ⟨h,e⟩|⟨h,e⟩
  · exact hit_bound hh hL hu' (hp.trans hk) (hd'.trans hk) hd h e
  · exact flat_bound hh hL hu' h e
