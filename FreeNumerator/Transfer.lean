module

public import FreeNumerator.Inputs

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


open PrimeVariance

lemma cast_diff (q : ℕ) (he : (left x y a u:ℤ)-right x y b v = r*n) :
    (e₁ x y:ZMod q)*a*u - (e₂ x y:ZMod q)*v*b = (r:ZMod q)*n := by
  have hh := congrArg (fun z : ℤ => (z:ZMod q)) he
  simpa only [left,right,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Int.cast_mul] using hh

lemma inv_a (h : Safe x y a b u v) (hn : n.Coprime a)
    (he : (left x y a u:ℤ)-right x y b v = r*n) :
    (n:ZMod a)⁻¹ = -(r:ZMod a) * (e₂ x y:ZMod a)⁻¹ * (v:ZMod a)⁻¹ * (b:ZMod a)⁻¹ := by
  rw [← Int.cast_neg]
  apply inv_given _ hn (Nat.Coprime.of_dvd_left (er x y) (cop_w.mp h.fixed.aw).2.symm)
    h.loose.va h.ba
  have hh := cast_diff a he
  rw [natCast_self,mul_zero,zero_mul,zero_sub] at hh
  rw [Int.cast_neg,neg_mul,← hh,neg_neg]

lemma inv_b (h : Safe x y a b u v) (hn : n.Coprime b)
    (he : (left x y a u:ℤ)-right x y b v = r*n) :
    (n:ZMod b)⁻¹ = (r:ZMod b) * (e₁ x y:ZMod b)⁻¹ * (a:ZMod b)⁻¹ * (u:ZMod b)⁻¹ := by
  apply inv_given _ hn (Nat.Coprime.of_dvd_left (el x y) (cop_w.mp h.bw).1.symm)
    h.ba.symm h.bu.symm
  have hh := cast_diff b he
  rw [natCast_self,mul_zero,sub_zero] at hh
  exact hh.symm

theorem Safe.raw_left (d : Block) (hx : 0 < x) (ha : 0 < a) (h : Safe x y a b u t.v)
    (hn : n.Coprime (x*a)) (he : (left x y a u:ℤ)-right x y b t.v = t.r*n) :
    raw (x*a) (d.num (x*a) t.h) n =
      ch x ((d.num (x*a) t.h : ZMod x) * (a:ZMod x)⁻¹ * (n:ZMod x)⁻¹) *
      tone a (d.k (x*a)) (C d x y a) b t := by
  rw [raw_crt hx ha (cop_w.mp h.fixed.aw).1.symm hn,inv_a h (Nat.coprime_mul_iff_right.mp hn).2 he]
  unfold C tone partsum num Block.num
  push_cast
  congr 2
  ring

theorem Safe.raw_right (d : Block) (hy : 0 < y) (hb : 0 < b) (h : Safe x y a b u v)
    (hn : n.Coprime (y*b)) (he : (left x y a u:ℤ)-right x y b v = r*n)
    (hd : (d.c (y*b)).Coprime (y*b)) (j : ℕ) :
    conj (raw (y*b) (d.num (y*b) j) n) =
      ch y (ζ d y b j * (n:ZMod y)⁻¹) *
      phase (r * Sample.alpha (unitD d x y u b) a (d.k (y*b)) j) := by
  rw [raw_crt hy hb (cop_w.mp h.bw).2.symm hn,inv_b h (Nat.coprime_mul_iff_right.mp hn).2 he,
    map_mul,← ch_neg,← ch_neg,Sample.alpha_phase hb,h.unitD_eq hd]
  refine congrArg₂ (· * ·) (congrArg (ch y) ?_) (congrArg (ch b) ?_)
  · unfold ζ; ring
  · unfold D Block.num
    push_cast; ring

theorem transfer (d : Block) (N : ℝ) (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (h : Safe x y a b u t.v) (hm : meetAt (x*a) u (y*b) t.v n)
    (he : (left x y a u:ℤ)-right x y b t.v = t.r*n)
    (hd : (d.c (y*b)).Coprime (y*b)) (j : ℕ)
    (ho : (rows d N x y u (ζ d y b j) a).ok b t)
    (hn : (rows d N x y u (ζ d y b j) a).n b t = n) :
    d.wave (x*a) t.h n * conj (raw (y*b) (d.num (y*b) j) n) =
    (rows d N x y u (ζ d y b j) a).entry b t *
      phase (t.r * Sample.alpha (unitD d x y u b) a (d.k (y*b)) j) := by
  rw [Block.wave,h.raw_left d hx ha (Nat.coprime_mul_iff_right.mp hm.1).1 he,
    h.raw_right d hy hb (Nat.coprime_mul_iff_right.mp hm.2.1).1 he hd j,
    Row.entry,ite_eq_left ho,Row.shared,hn]
  dsimp only [rows,coeff]
  ring

