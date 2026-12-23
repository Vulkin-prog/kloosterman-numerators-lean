module

public import FreeNumerator.Residues

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

variable {x a b s t n q u v : ℕ} {r : ℤ}

private theorem crt_e (hx : 0 < x) (ha : 0 < a) (hc : x.Coprime a)
    {m d f : ℤ} (hd : (d:ZMod x) = m * (a:ZMod x)⁻¹)
    (hf : (f:ZMod a) = m * (x:ZMod a)⁻¹) :
    e (x*a) m = e x d * e a f := by
  rw [← e_reduce ha d,← e_reduce hx (q := a) f,Nat.mul_comm a x,← e_add]
  apply e_dvd (Nat.mul_pos hx ha)
  rw [Int.natCast_dvd]
  apply hc.mul_dvd_of_dvd_of_dvd
  · rw [← Int.natCast_dvd,← intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hd,natCast_self,zero_mul,add_zero,mul_comm (a:ZMod x),mul_assoc,
      inv_mul_of_unit _ ((isUnit_iff_coprime ..).mpr hc.symm),mul_one,sub_self]
  · rw [← Int.natCast_dvd,← intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hf,natCast_self,zero_mul,zero_add,mul_comm (x:ZMod a),mul_assoc,
      inv_mul_of_unit _ ((isUnit_iff_coprime ..).mpr hc),mul_one,sub_self]

theorem crt_ch (hx : 0 < x) (ha : 0 < a) (hc : x.Coprime a) (z : ZMod (x*a)) :
    ch (x*a) z =
    ch x (castHom (dvd_mul_right x a) (ZMod x) z * (a:ZMod x)⁻¹) *
    ch a (castHom (dvd_mul_left a x) (ZMod a) z * (x:ZMod a)⁻¹) := by
  obtain ⟨m,rfl⟩ := intCast_surjective z
  rw [map_intCast,map_intCast]
  obtain ⟨d,hd⟩ := intCast_surjective ((m:ZMod x) * (a:ZMod x)⁻¹)
  obtain ⟨f,hf⟩ := intCast_surjective ((m:ZMod a) * (x:ZMod a)⁻¹)
  rw [← hd,← hf,ch_int (Nat.mul_pos hx ha),ch_int hx,ch_int ha]
  exact crt_e hx ha hc hd hf

def raw (q : ℕ) (u : ℤ) (n : ℕ) := ch q ((u:ZMod q)*(n:ZMod q)⁻¹)

@[simp] theorem raw_norm (q : ℕ) (u : ℤ) (n : ℕ) : ‖raw q u n‖ = 1 := ch_norm ..

theorem raw_crt (hx : 0 < x) (ha : 0 < a) (hc : x.Coprime a) (hn : n.Coprime (x*a))
    (l : ℤ) :
    raw (x*a) l n =
     ch x ((l:ZMod x)*(a:ZMod x)⁻¹*(n:ZMod x)⁻¹) *
     ch a ((l:ZMod a)*(x:ZMod a)⁻¹*(n:ZMod a)⁻¹) := by
  have hu := (isUnit_iff_coprime ..).mpr hn
  rw [raw,crt_ch hx ha hc]
  simp only [map_mul,map_intCast,inv_map _ hu,map_natCast]
  rw [mul_right_comm _ (n:ZMod x)⁻¹,mul_right_comm _ (n:ZMod a)⁻¹]

theorem unit_nat (h : x.Coprime a) : IsUnit (x:ZMod a) :=
  (isUnit_iff_coprime ..).mpr h

lemma inv_given (hr : (r:ZMod a) * n = (b:ZMod a)*v*u) (hn : n.Coprime a)
    (hb : b.Coprime a) (hv : v.Coprime a) (hu : u.Coprime a) :
    (n:ZMod a)⁻¹ = r*(b:ZMod a)⁻¹*(v:ZMod a)⁻¹*(u:ZMod a)⁻¹ := by
  apply (unit_nat hn).mul_left_cancel
  rw [mul_inv_of_unit _ (unit_nat hn),← mul_assoc,← mul_assoc,← mul_assoc,
    mul_comm (n:ZMod a) (r:ZMod a),hr]
  symm
  calc
    _ = ((b:ZMod a)*(b:ZMod a)⁻¹)*((v:ZMod a)*(v:ZMod a)⁻¹)*((u:ZMod a)*(u:ZMod a)⁻¹) := by ring
    _ = 1 := by rw [mul_inv_of_unit _ (unit_nat hb),mul_inv_of_unit _ (unit_nat hv),
        mul_inv_of_unit _ (unit_nat hu),one_mul,one_mul]

lemma cop_of_diff (h : s.Coprime t) (hd : (s:ℤ)-t = r*n) :
    r.natAbs.Coprime (s*t) ∧ n.Coprime (s*t) := by
  rw [← Nat.coprime_mul_iff_left,← Int.natAbs_natCast n,← Int.natAbs_mul,← hd,
    Nat.coprime_mul_iff_right]
  constructor
  · have hu := Int.gcd_sub_self_left (s:ℤ) (t:ℤ)
    rw [← Int.natAbs_neg,neg_sub]
    simp only [Int.gcd,Int.natAbs_natCast] at hu
    exact hu.trans h.symm.gcd_eq_one
  · have hu := Int.gcd_sub_self_left (t:ℤ) (s:ℤ)
    simp only [Int.gcd,Int.natAbs_natCast] at hu
    exact hu.trans h.gcd_eq_one

