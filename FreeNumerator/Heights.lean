module

public import FreeNumerator.Exceptional
public import FreeNumerator.Determinant

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Numerators
abbrev Rows := (a : ℕ) → Row a

structure Batch (S : Finset Tr) (s : Finset ℕ) (rows : Rows)
    (X A B W U H R : ℝ) : Prop where
  win : Window S U H R
  base : 2 ≤ X
  apos : 0 < A
  bpos : 0 ≤ B
  wpos : 0 ≤ W
  amax : 2*A ≤ X
  vmax : 64*U ≤ X
  rmax : R ≤ X
  sub : s ⊆ box A
  valid : ∀ a ∈ s, (rows a).Valid S H
  w : ∀ a ∈ s, ((rows a).w : ℝ) ≤ W
  u : ∀ a ∈ s, ((rows a).u : ℝ) ≤ X
  n : ∀ a ∈ s, 0 ≤ (rows a).N ∧ 2*(rows a).N ≤ X

namespace Batch
variable {S : Finset Tr} {s : Finset ℕ} {rows : Rows} {X A B W U H R L : ℝ}
  {a : ℕ} {z : List4} (h : Batch S s rows X A B W U H R)
include h

theorem xp : 0 < X := lt_of_lt_of_le (by norm_num) h.base
theorem xo : 1 ≤ X := le_trans (by norm_num) h.base
theorem xe : X ≤ X^8 := le_self_pow₀ h.xo (by decide)
theorem small : H ≤ X := by linarith [h.win.upos,h.win.range.2.1,h.vmax]
theorem aa (ha : a ∈ s) : (a : ℝ) ≤ X := (le_box h.apos.le (h.sub ha)).trans h.amax
theorem vs {t : Tr} (ht : t ∈ S) : (t.v : ℝ) ≤ X := (h.win.small _ ht).trans h.vmax

theorem vi (ha : a ∈ s) (hz : z ∈ lists S) : (rows a).u * (V z : ℝ) ≤ X^8 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_quads.mp (mem_filter.mp hz).1
  unfold V
  push_cast
  have hx := h.xp
  calc
    _ ≤ X * (X*X*X*X) := by
      have := h.u a ha; have := h.vs h₁; have := h.vs h₂; have := h.vs h₃; have := h.vs h₄
      gcongr
    _ = X^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h.xo (by decide)

lemma form_bd (f : Tr → ℤ) (hf : ∀ t ∈ S, |(f t : ℝ)| ≤ X^2)
    (hz : z ∈ lists S) : |(form f z : ℝ)| ≤ X^8 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_quads.mp (mem_filter.mp hz).1
  have hx := h.xp
  have term {t i j k : Tr} (ht : t ∈ S) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
      |(f t : ℝ)*i.v*j.v*k.v| ≤ X^5 := by
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rw [show X^5 = X^2*X*X*X by ring]
    have := hf t ht; have := h.vs hi; have := h.vs hj; have := h.vs hk
    gcongr
  unfold form
  push_cast
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (term h₁ h₂ h₃ h₄) (term h₂ h₁ h₃ h₄)))
    (term h₃ h₁ h₂ h₄))) (term h₄ h₁ h₂ h₃)).trans ?_)
  rw [show X^5+X^5+X^5+X^5 = X^5*4 by ring, show X^8 = X^5*X^3 by ring]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (4:ℝ) ≤ 2^3)
    (pow_le_pow_left₀ (by norm_num) h.base _)) (by positivity)

lemma f (hz : z ∈ lists S) : |(F z : ℝ)| ≤ X^8 :=
  h.form_bd Tr.r (fun t ht => ((h.win.rad t ht).trans h.rmax).trans
    (le_self_pow₀ h.xo (by decide))) hz

lemma g (hz : z ∈ lists S) : |(G z : ℝ)| ≤ X^8 := by
  refine h.form_bd _ ?_ hz
  intro t ht
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),sq]
  exact mul_le_mul ((h.win.rad _ ht).trans h.rmax) ((h.win.freq _ ht).trans h.small)
    (by positivity) h.xp.le

lemma dtau (hL : Scale (X^8) L) {i j : List4} (hi : i ∈ lists S) (hj : j ∈ lists S) :
    ((det F G i j).natAbs.divisors.card : ℝ) ≤ L := by
  apply hL.tau_abs
  unfold det
  push_cast
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  have hx := hL.xpos
  calc
    _ ≤ X^8*X^8 + X^8*X^8 := by
      have := h.f hi; have := h.g hi; have := h.f hj; have := h.g hj
      gcongr
    _ = (X^8)^2 * 2 := by ring
    _ ≤ (X^8)^2 * X^8 := mul_le_mul_of_nonneg_left hL.base (by positivity)
    _ = (X^8)^3 := by ring
    _ ≤ _ := hL.xpow (by decide)
