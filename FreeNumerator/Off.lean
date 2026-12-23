module

public import FreeNumerator.Block

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


def g (x y : ℕ) := x.gcd y
def w (x y : ℕ) := x.lcm y
def e₁ (x y : ℕ) := x / g x y
def e₂ (x y : ℕ) := y / g x y
def left (x y a u : ℕ) := e₁ x y*a*u
def right (x y b v : ℕ) := e₂ x y*v*b

theorem gpos (hx : 0 < x) : 0 < g x y := Nat.gcd_pos_of_pos_left _ hx
theorem wpos (hx : 0 < x) (hy : 0 < y) : 0 < w x y := Nat.lcm_pos hx hy

theorem gl (x y : ℕ) : g x y * e₁ x y = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
theorem gr (x y : ℕ) : g x y * e₂ x y = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
theorem el (x y : ℕ) : e₁ x y ∣ x := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
theorem er (x y : ℕ) : e₂ x y ∣ y := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)

theorem link_l (x y a u : ℕ) : g x y * left x y a u = x*a*u := by
  rw [left,← mul_assoc,← mul_assoc,gl]
theorem link_r (x y b v : ℕ) : g x y * right x y b v = y*b*v := by
  rw [right,← mul_assoc,← mul_assoc,gr,mul_right_comm]

theorem wcast (hx : 0 < x) (y : ℕ) : (w x y : ℝ) = x*y/(g x y:ℝ) := by
  have hp := gpos (y := y) hx
  rw [eq_div_iff (by positivity),← Nat.cast_mul,mul_comm]
  exact_mod_cast Nat.gcd_mul_lcm x y

theorem cop_w : n.Coprime (w x y) ↔ n.Coprime x ∧ n.Coprime y :=
  ⟨fun h => ⟨Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left ..) h,
    Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right ..) h⟩,
    fun h => Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..) (h.1.mul_right h.2)⟩

structure Fixed (x y a u : ℕ) : Prop where
  aw : a.Coprime (w x y)
  uw : u.Coprime (w x y)
  ua : u.Coprime a

structure Loose (x y a u v : ℕ) : Prop where
  vw : v.Coprime (w x y)
  va : v.Coprime a
  uv : u.Coprime v

structure Safe (x y a b u v : ℕ) : Prop where
  fixed : Fixed x y a u
  loose : Loose x y a u v
  ba : b.Coprime a
  bw : b.Coprime (w x y)
  bu : b.Coprime u
  bv : b.Coprime v

theorem safe : Safe x y a b u v ↔ Split x y a b ∧ Good (x*a) u (y*b) v := by
  constructor
  · rintro ⟨⟨ha,hu,hua⟩,⟨hv,hva,huv⟩,hba,hb,hbu,hbv⟩
    rw [cop_w] at ha hu hv hb
    exact ⟨⟨ha.1,ha.2,hb.1,hb.2,hba.symm⟩,hu.1.mul_right hua,hu.2.mul_right hbu.symm,
      hv.1.mul_right hva,hv.2.mul_right hbv.symm,huv⟩
  · rintro ⟨s,h⟩
    have hu := Nat.coprime_mul_iff_right.mp h.us
    have hu' := Nat.coprime_mul_iff_right.mp h.ut
    have hv := Nat.coprime_mul_iff_right.mp h.vs
    have hv' := Nat.coprime_mul_iff_right.mp h.vt
    exact ⟨⟨cop_w.mpr ⟨s.ax,s.ay⟩,cop_w.mpr ⟨hu.1,hu'.1⟩,hu.2⟩,
      ⟨cop_w.mpr ⟨hv.1,hv'.1⟩,hv.2,h.uv⟩,s.ab.symm,cop_w.mpr ⟨s.bx,s.byc⟩,
      hu'.2.symm,hv'.2.symm⟩

theorem Safe.lr (h : Safe x y a b u v) (hx : 0 < x) :
    (left x y a u).Coprime (right x y b v) := by
  have h₁ := Nat.coprime_div_gcd_div_gcd (m := x) (n := y) (gpos hx)
  have he : (e₁ x y).Coprime (e₂ x y) := h₁
  have ha := Nat.Coprime.of_dvd_right (er x y) (cop_w.mp h.fixed.aw).2
  have hu := Nat.Coprime.of_dvd_right (er x y) (cop_w.mp h.fixed.uw).2
  have hb := Nat.Coprime.of_dvd_right (el x y) (cop_w.mp h.bw).1
  have hv := Nat.Coprime.of_dvd_right (el x y) (cop_w.mp h.loose.vw).1
  exact ((he.mul_right hv.symm).mul_right hb.symm).mul_left
    ((ha.mul_right h.loose.va.symm).mul_right h.ba.symm) |>.mul_left
      ((hu.mul_right h.loose.uv).mul_right h.bu.symm)

theorem Safe.difference (h : Safe x y a b u v) (hx : 0 < x)
    (he : (left x y a u:ℤ)-right x y b v = r*n) :
    (r.natAbs.Coprime (e₂ x y*v) ∧ r.natAbs.Coprime a) ∧
    (n.Coprime a ∧ n.Coprime u) ∧ (n.Coprime b ∧ n.Coprime v) := by
  have hd := cop_of_diff (h.lr hx) he
  simp only [left,right,Nat.coprime_mul_iff_right] at hd
  exact ⟨⟨Nat.coprime_mul_iff_right.mpr hd.1.2.1,hd.1.1.1.2⟩,⟨hd.2.1.1.2,hd.2.1.2⟩,hd.2.2.2,hd.2.2.1.2⟩
