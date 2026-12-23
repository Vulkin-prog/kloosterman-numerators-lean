module

public import FreeNumerator.Phases

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Kl
open ZMod

variable {p k m q : ℕ}

lemma ordered_divisors (hp : p.Prime) (hm : m = p^k) {a b : ℕ} (ha : a ∣ m) (hb : b ∣ m) :
    a ∣ b ∨ b ∣ a := by
  subst m
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)

/-- The factor 2 handles the dyadic case without any separate lifting argument. -/
lemma double_factor (hp : p.Prime) (hm : m = p^k) {a b z : ℤ}
    (h : (m : ℤ) ∣ a*b) (hz : z.natAbs.Coprime m) (he : a + b = 2*z) :
    (m : ℤ) ∣ 2*a ∨ (m : ℤ) ∣ 2*b := by
  have aux {x y : ℤ} (e : x+y = 2*z) (hxy : Int.gcd m x ∣ Int.gcd m y)
      (hd : (m : ℤ) ∣ x*y) : (m : ℤ) ∣ 2*y := by
    let d := Int.gcd m x
    have d1 : (d : ℤ) ∣ x := Int.gcd_dvd_right ..
    have d2 : (d : ℤ) ∣ y := (Int.natCast_dvd_natCast.mpr hxy).trans (Int.gcd_dvd_right ..)
    have d3 := dvd_add d1 d2
    rw [e,Int.natCast_dvd,Int.natAbs_mul] at d3
    have dm : d ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)
    have hz' : d.Coprime z.natAbs := hz.symm.of_dvd_left dm
    have dd := Int.natCast_dvd.mpr (hz'.dvd_of_dvd_mul_right d3)
    exact (Int.dvd_gcd_mul_iff_dvd_mul.mpr hd).trans (mul_dvd_mul dd dvd_rfl)
  rcases ordered_divisors hp hm
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (m:ℤ) a))
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (m:ℤ) b)) with hh|hh
  · exact Or.inr (aux he hh h)
  · exact Or.inl (aux ((add_comm _ _).trans he) hh (by rwa [mul_comm]))

variable [NeZero q]

lemma root_alternatives (hp : p.Prime) (hm : m = p^k) (hd : m ∣ q)
    (x y : (ZMod q)ˣ) (z : (ZMod q)ˣ → ZMod m)
    (hz : ∀ t, z t = castHom hd (ZMod m) (t : ZMod q)) (hs : z x ^ 2 = z y ^ 2) :
    2 * z x = 2 * z y ∨ 2 * z x = -(2 * z y) := by
  let X := (x : ZMod q).val
  let Y := (y : ZMod q).val
  have hh (t : (ZMod q)ˣ) : (((t : ZMod q).val : ℤ) : ZMod m) = z t := by
    rw [hz,Int.cast_natCast,← map_natCast (castHom hd (ZMod m)),natCast_zmod_val]
  have hx : ((X : ℤ) : ZMod m) = z x := hh x
  have hy : ((Y : ℤ) : ZMod m) = z y := hh y
  have he : (m : ℤ) ∣ ((X : ℤ) - Y) * (X + (Y:ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_sub,Int.cast_add,hx,hy,
      mul_comm,← sq_sub_sq,hs,sub_self]
  have hz' : (X:ℤ).natAbs.Coprime m := by
    rw [Int.natAbs_natCast]
    exact (ZMod.val_coe_unit_coprime x).of_dvd_right hd
  rcases double_factor hp hm he hz' (by ring) with h|h
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_ofNat,
      Int.cast_sub,hx,hy,mul_sub,sub_eq_zero] at h
    exact h
  · right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_ofNat,
      Int.cast_add,hx,hy,mul_add] at h
    exact eq_neg_of_add_eq_zero_left h

/-- Count a residue of a positive multiple of the argument by the quotient in a short progression. -/
lemma count_mul {c : ℕ} (hc : 0 < c) {α : Type*} (s : Finset α) (f : α → ZMod q) (hf : Function.Injective f)
    (hd : m ∣ q) (t : ZMod m) (ht : ∀ x ∈ s, (c:ZMod m) * (f x).val = t) :
    (s.card : ℝ) * m ≤ c*q := by
  let g (x : α) := (c * (f x).val) / m
  have hh (x : α) : g x < c*q / m := by
    have hlt : g x * m < c*q := lt_of_le_of_lt (Nat.div_mul_le_self ..)
      (Nat.mul_lt_mul_of_pos_left (f x).val_lt hc)
    exact Nat.lt_of_mul_lt_mul_right (show g x * m < (c*q/m)*m by
      rwa [Nat.div_mul_cancel (dvd_mul_of_dvd_right hd c)])
  have hi {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hg : g x = g y) : x = y := by
    have he : ((c * (f x).val : ℕ) : ZMod m) = ((c * (f y).val : ℕ) : ZMod m) := by
      push_cast; rw [ht x hx,ht y hy]
    have hmod := (natCast_eq_natCast_iff ..).mp he
    apply hf
    apply val_injective q
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [← Nat.mod_add_div (c * (f x).val) m,← Nat.mod_add_div (c * (f y).val) m,
      show c * (f x).val % m = c * (f y).val % m from hmod,
      show c * (f x).val / m = c * (f y).val / m from hg]
  have hc := card_le_card_of_injOn g (t := range (c*q/m))
    (fun x _ => mem_range.mpr (hh x)) (fun _ hx _ hy e => hi hx hy e)
  rw [card_range] at hc
  have le := Nat.mul_le_mul_right m hc
  rw [Nat.div_mul_cancel (dvd_mul_of_dvd_right hd c)] at le
  exact_mod_cast le

def rootScale (p : ℕ) : ℕ := if p = 2 then 2 else 1

lemma rootScale_pos (p : ℕ) : 0 < rootScale p := by unfold rootScale; split <;> decide

lemma cancel_two (hp : p.Prime) (hm : m = p^k) {x y : ZMod m}
    (h : 2 * x = 2 * y) : (rootScale p:ZMod m) * x = rootScale p * y := by
  by_cases he : p = 2
  · simpa only [rootScale,he,ite_true,Nat.cast_ofNat] using h
  have hu : IsUnit (2:ZMod m) := by
    have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr he).symm.pow_right k
    simpa only [Nat.cast_ofNat] using (isUnit_iff_coprime 2 m).mpr (hm.symm ▸ hc)
  rw [hu.mul_left_cancel h]

theorem count_roots (hp : p.Prime) (hm : m = p^k) (hd : m ∣ q)
    (s : Finset (ZMod q)ˣ) (a b : ZMod m) (ha : IsUnit a)
    (hs : ∀ x ∈ s, b * (castHom hd (ZMod m) (x : ZMod q))^2 = a) :
    (s.card : ℝ) * m ≤ (2 * rootScale p) * q := by
  let z (x : (ZMod q)ˣ) := castHom hd (ZMod m) (x : ZMod q)
  rcases s.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]; positivity
  have hh (x : (ZMod q)ˣ) (hx : x ∈ s) : z x ^ 2 = z y ^ 2 := by
    apply ha.mul_left_cancel
    have e : b * z x ^ 2 = a := hs _ hx
    have e' : b * z y ^ 2 = a := hs _ hy
    calc
      _ = b * z y ^ 2 * z x ^ 2 := by rw [e']
      _ = b * z x ^ 2 * z y ^ 2 := by ring
      _ = _ := by rw [e]
  have hv (x : (ZMod q)ˣ) : (((x : ZMod q).val) : ZMod m) = z x := by
    unfold z
    rw [← map_natCast (castHom hd (ZMod m)),natCast_zmod_val]
  let P (x : (ZMod q)ˣ) := 2*z x = 2*z y
  have h₁ := count_mul (rootScale_pos p) (s.filter P) (fun u => (u : ZMod q)) Units.val_injective hd
    (rootScale p * z y) (fun x hx => by rw [hv]; exact cancel_two hp hm (mem_filter.mp hx).2)
  have h₂ := count_mul (rootScale_pos p) (s.filter (fun x => ¬P x)) (fun u => (u : ZMod q))
    Units.val_injective hd (rootScale p * (-z y)) (fun x hx => by
      rw [hv]
      apply cancel_two hp hm
      rw [mul_neg]
      exact (root_alternatives hp hm hd x y z (fun _ => rfl) (hh x (mem_filter.mp hx).1)).resolve_left (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := s) P,Nat.cast_add,add_mul]
  linarith
