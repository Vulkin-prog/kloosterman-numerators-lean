module

public import FreeNumerator.AP

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Lin

/-- Solve p - t*b = r*n with the sign retained. -/
def sol (p t : ℕ) (r : ℤ) (b : ℕ) := (((p : ℤ) - (t:ℤ)*b)/r).toNat

structure Fits (N : ℝ) (w p t : ℕ) (r : ℤ) (b : ℕ) : Prop where
  eq : (p : ℤ) - (t : ℤ)*b = r * sol p t r b
  range : sol p t r b ∈ box N
  cop : (sol p t r b).Coprime w

variable {N : ℝ} {w p t b c x y z n : ℕ} {r : ℤ}

lemma unique (hr : r ≠ 0) (h : (p : ℤ) - (t:ℤ)*b = r*n) : sol p t r b = n := by
  rw [sol,h,Int.mul_ediv_cancel_left _ hr,Int.toNat_natCast]

lemma make (hr : r ≠ 0) (h : (p : ℤ) - (t:ℤ)*b = r*n)
    (hn : n ∈ box N) (hc : n.Coprime w) : Fits N w p t r b := by
  have he := unique hr h
  exact ⟨by rw [he]; exact h,by rw [he]; exact hn,by rw [he]; exact hc⟩

lemma fixed_class (ht : r.natAbs.Coprime t)
    (hx : Fits N w p t r x) (hy : Fits N w p t r y) :
    x ≡ y [MOD r.natAbs] := by
  apply Nat.ModEq.cancel_left_of_coprime ht.gcd_eq_one
  rw [Nat.modEq_iff_dvd,Int.natAbs_dvd,Nat.cast_mul,Nat.cast_mul]
  exact ⟨(sol p t r x : ℤ) - sol p t r y, by linear_combination hx.eq - hy.eq⟩

lemma local_congruence (hr : r ≠ 0) (hx : Fits N w p t r x)
    (hy : Fits N w p t r y) (hd : x ≡ y [MOD r.natAbs*w]) :
    sol p t r x ≡ sol p t r y [MOD w] := by
  rw [Nat.modEq_iff_dvd]
  apply (mul_dvd_mul_iff_left hr).mp
  rw [mul_sub,← hy.eq,← hx.eq,show (p:ℤ)-t*(y:ℤ) - (p-t*(x:ℤ)) =
    -(t:ℤ)*(y-(x:ℤ)) by ring]
  apply dvd_mul_of_dvd_right
  have he : r*(w:ℤ) ∣ (r.natAbs*w : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_dvd_mul (Int.dvd_natAbs.mpr dvd_rfl) dvd_rfl
  exact he.trans hd.dvd

theorem between (hr : r ≠ 0) (hx : Fits N w p t r x) (hy : Fits N w p t r y)
    (hxz : x ≤ z) (hzy : z ≤ y) (hd : x ≡ z [MOD r.natAbs*w]) :
    Fits N w p t r z := by
  have he : r*(w:ℤ) ∣ (r.natAbs*w : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_dvd_mul (Int.dvd_natAbs.mpr dvd_rfl) dvd_rfl
  obtain ⟨i,hi⟩ := he.trans hd.dvd
  let m := (sol p t r x : ℤ) - w*i*t
  have hm : (p:ℤ) - (t:ℤ)*z = r*m := by
    unfold m; linear_combination hx.eq - (t : ℤ)*hi
  have h₁ : r * m ≤ r * sol p t r x := by
    rw [← hm,← hx.eq]
    exact sub_le_sub_left (by gcongr) _
  have h₂ : r * (sol p t r y : ℤ) ≤ r * m := by
    rw [← hm,← hy.eq]
    exact sub_le_sub_left (by gcongr) _
  have hmem : (⌊N⌋₊ : ℤ) < m ∧ m ≤ (⌊2*N⌋₊ : ℤ) := by
    have ax := mem_Ioc.mp hx.range
    have ay := mem_Ioc.mp hy.range
    rcases lt_or_gt_of_ne hr with h|h
    · have h₃ : (sol p t r x : ℤ) ≤ m := le_of_mul_le_mul_left (by nlinarith only [h₁]) (neg_pos.mpr h)
      have h₄ : m ≤ (sol p t r y : ℤ) := le_of_mul_le_mul_left (by nlinarith only [h₂]) (neg_pos.mpr h)
      omega
    · have h₃ := le_of_mul_le_mul_left h₁ h
      have h₄ := le_of_mul_le_mul_left h₂ h
      omega
  have he' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hc : m.toNat ≡ sol p t r x [MOD w] := by
    rw [Nat.modEq_iff_dvd,he']
    exact ⟨i*t, by unfold m; ring⟩
  exact make hr (n := m.toNat) (by rwa [he']) (mem_Ioc.mpr (by omega))
    (show m.toNat.gcd w = 1 from hc.gcd_eq.trans hx.cop.gcd_eq_one)
