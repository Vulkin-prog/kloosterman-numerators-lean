module

public import FreeNumerator.Joint

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real Sample
variable {Q U H R x y g : ℝ}

/-- The elementary parameter inequalities for s₀ = x ≥ y = t₀. -/
structure Shared (Q H R x y g : ℝ) : Prop where
  q : 1 ≤ Q
  y1 : 1 ≤ y
  g1 : 1 ≤ g
  yx : y ≤ x
  xq : x ≤ 2*Q
  h : 0 < H
  hr : H ≤ R
  hq : H ≤ √Q

def main7 (Q U H R : ℝ) := Q^4 * (U^2 * H^5 * R + U^4 * H^7 * R^4 / √Q)

namespace Shared
variable (p : Shared Q H R x y g)
include p

theorem qp : 0 < Q := zero_lt_one.trans_le p.q
theorem xp : 0 < x := zero_lt_one.trans_le (p.y1.trans p.yx)
theorem yp : 0 < y := zero_lt_one.trans_le p.y1
theorem gp : 0 < g := zero_lt_one.trans_le p.g1
theorem rp : 0 < R := p.h.trans_le p.hr

theorem e_bound :
    E (Q/x) (Q/y) H (R/g) * y * √x ≤ 7*g*x^2 := by
  have hx := p.xp; have hy := p.yp; have hg := p.gp; have hq := p.qp
  have hr := p.rp; have hh := p.h
  have h1 := p.y1.trans p.yx
  have hx1 : √x ≤ x := (Real.sqrt_le_iff).mpr ⟨hx.le,le_self_pow₀ h1 (by decide)⟩
  have hx2 : H*√x ≤ 2*Q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt hx.le,mul_pow]
    have h2 : H^2 ≤ Q := by simpa [sq_sqrt hq.le] using pow_le_pow_left₀ hh.le p.hq 2
    exact (mul_le_mul h2 p.xq hx.le hq.le).trans (by nlinarith [sq_nonneg Q])
  have hyx := p.yx
  have hR : H/R ≤ 1 := (div_le_one hr).mpr p.hr
  have hX : y ≤ x*g := hyx.trans (le_mul_of_one_le_right hx.le p.g1)
  have he : x+y ≤ 2*x := by linarith
  have ht : (x+y)*g*(H/R) ≤ 2*x*g := by
    exact (mul_le_of_le_one_right (by positivity) hR).trans (by gcongr)
  calc
    _ = (y+(x+y)*g*(H/R))*√x + (x+y)*y*(H*√x)/Q := by unfold E; field_simp; ring
    _ ≤ (x*g+2*x*g)*x + (2*x)*x*(2*Q)/Q := by gcongr
    _ = 3*g*x^2 + 4*x^2 := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right p.g1 (sq_nonneg x)]

theorem first :
    E (Q/x) (Q/y) H (R/g) / (g*x^2*y) ≤ 16 := by
  have hq := p.qp; have hx := p.xp; have hy := p.yp; have hg := p.gp
  have hh := p.h; have hr := p.rp
  have he : 0 ≤ E (Q/x) (Q/y) H (R/g) := zero_le_one.trans
    (Eone (by positivity) (by positivity) hh.le (by positivity))
  have hs : 1 ≤ √x := Real.one_le_sqrt.mpr (p.y1.trans p.yx)
  have hy1 := p.y1
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ E (Q/x) (Q/y) H (R/g) * y * √x :=
      (le_mul_of_one_le_right he hy1).trans (le_mul_of_one_le_right (by positivity) hs)
    _ ≤ _ := p.e_bound.trans <| by
      nlinarith [mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ g*x^2),
        show 0 < g*x^2 by positivity]

theorem second :
    E (Q/x) (Q/y) H (R/g) * √x * (1+y^2/g) / (g^4*x^2*y) ≤ 16 := by
  have hq := p.qp; have hx := p.xp; have hy := p.yp; have hg := p.gp
  have hh := p.h; have hr := p.rp
  have he : 0 ≤ E (Q/x) (Q/y) H (R/g) := zero_le_one.trans
    (Eone (by positivity) (by positivity) hh.le (by positivity))
  have hy' : 1 + y^2/g ≤ 2*y^2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ p.y1) (div_le_self (sq_nonneg _) p.g1)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ E (Q/x) (Q/y) H (R/g) * √x * (2*y^2) := by gcongr
    _ = 2 * (E (Q/x) (Q/y) H (R/g) * y * √x) * y := by ring
    _ ≤ 2 * (7*g*x^2) * y := by gcongr 2 * ?_ * y; exact p.e_bound
    _ = 14 * (g*x^2*y) := by ring
    _ ≤ _ := by
      have hg4 : g ≤ g^4 := le_self_pow₀ p.g1 (by decide)
      gcongr; norm_num

theorem bound (U : ℝ) :
    joint (Q/x) (Q/y) (x*y/g) U H (R/g) y ≤ 16 * main7 Q U H R := by
  have hq := p.qp; have hx := p.xp; have hy := p.yp; have hg := p.gp
  have hh := p.h; have hr := p.rp
  let e := E (Q/x) (Q/y) H (R/g)
  calc
    _ = Q^4 * ((e / (g*x^2*y)) * (U^2 * H^5 * R) +
        e * √x * (1+y^2/g) / (g^4*x^2*y) * (U^4 * H^7 * R^4 / √Q)) := by
        unfold joint term6 e
        rw [Real.sqrt_div hq.le]
        field_simp
    _ ≤ Q^4 * (16 * (U^2 * H^5 * R) + 16 * (U^4 * H^7 * R^4 / √Q)) := by
      have hf := p.first; have hs := p.second
      gcongr
    _ = _ := by unfold main7; ring
