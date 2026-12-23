module

public import FreeNumerator.Scale

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

variable {s t x y a b : ℕ} {Q : ℝ}

/-- The entire s-part supported on prime divisors of t. -/
def share (s t : ℕ) := s.gcd (t^s)
def rest (s t : ℕ) := s / share s t

theorem share_pos (hs : 0 < s) : 0 < share s t := Nat.gcd_pos_of_pos_left _ hs
theorem share_dvd (s t : ℕ) : share s t ∣ s := Nat.gcd_dvd_left ..
theorem share_rest (s t : ℕ) : share s t * rest s t = s := Nat.mul_div_cancel' (share_dvd ..)

theorem rest_pos (hs : 0 < s) : 0 < rest s t :=
  Nat.div_pos (Nat.le_of_dvd hs (share_dvd ..)) (share_pos hs)

theorem common_primes (hs : 0 < s) (ht : 0 < t) :
    (share s t).primeFactors = s.primeFactors ∩ t.primeFactors := by
  rw [share,Nat.primeFactors_gcd hs.ne' (pow_ne_zero _ ht.ne'),Nat.primeFactors_pow _ hs.ne']

theorem share_max (hs : 0 < s) (ht : 0 < t) (hd : x ∣ s)
    (hx : x.primeFactors ⊆ t.primeFactors) : x ∣ share s t :=
  Nat.dvd_gcd hd (((Nat.dvd_pow_self_iff (Nat.pos_of_dvd_of_pos hd hs).ne' ht.ne').mpr hx).trans
    (pow_dvd_pow t (Nat.le_of_dvd hs hd)))

theorem rest_cop (hs : 0 < s) (ht : 0 < t) : (rest s t).Coprime t := by
  by_contra hn
  obtain ⟨p,hp,hpr,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd : share s t * p ∣ s := by
    exact (mul_dvd_mul_left _ hpr).trans (share_rest s t).dvd
  have hh : (share s t * p).primeFactors ⊆ t.primeFactors := by
    rw [Nat.primeFactors_mul (share_pos hs).ne' hp.ne_zero,common_primes hs ht]
    exact union_subset inter_subset_right (Nat.primeFactors_mono hpt ht.ne')
  have he := Nat.le_of_dvd (share_pos hs) (share_max hs ht hd hh)
  exact (not_le_of_gt (lt_mul_of_one_lt_right (share_pos hs) hp.one_lt)) he

theorem cop_support (hx : 0 < x) (ht : 0 < t) (hd : x.primeFactors ⊆ t.primeFactors)
    (ha : a.Coprime t) : a.Coprime x :=
  Nat.Coprime.of_dvd_right ((Nat.dvd_pow_self_iff hx.ne' ht.ne').mpr hd) (ha.pow_right x)

theorem share_eq (ha : 0 < a) (hx : 0 < x) (ht : 0 < t)
    (hr : x.primeFactors ⊆ t.primeFactors) (hc : a.Coprime t) :
    share (x*a) t = x := by
  have hs := Nat.mul_pos hx ha
  have hd := share_dvd (x*a) t
  refine Nat.dvd_antisymm ?_ (share_max hs ht (dvd_mul_right ..) hr)
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) (hc.pow_right (x*a)).symm).dvd_of_dvd_mul_right hd

structure Split (x y a b : ℕ) : Prop where
  ax : a.Coprime x
  ay : a.Coprime y
  bx : b.Coprime x
  byc : b.Coprime y
  ab : a.Coprime b

theorem Split.flip (h : Split x y a b) : Split y x b a := ⟨h.byc,h.bx,h.ay,h.ax,h.ab.symm⟩

theorem Split.swap : Split x y a b ↔ Split y x b a := ⟨flip,flip⟩

theorem split_rest (hs : 0 < s) (ht : 0 < t) :
    Split (share s t) (share t s) (rest s t) (rest t s) := by
  have cop {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : (rest u v).Coprime (share u v) :=
    cop_support (share_pos hu) hv (by rw [common_primes hu hv]; exact inter_subset_right)
      (rest_cop hu hv)
  exact ⟨cop hs ht,Nat.Coprime.of_dvd_right (share_dvd ..) (rest_cop hs ht),
    Nat.Coprime.of_dvd_right (share_dvd ..) (rest_cop ht hs),cop ht hs,
    Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (share_dvd ..)) (rest_cop hs ht)⟩

theorem Split.share_first (h : Split x y a b) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (he : x.primeFactors = y.primeFactors) :
    share (x*a) (y*b) = x :=
  share_eq ha hx (Nat.mul_pos hy hb)
    (by rw [he]; exact Nat.primeFactors_mono (dvd_mul_right ..) (Nat.mul_pos hy hb).ne')
    (h.ay.mul_right h.ab)

lemma in_scaled (hq : 0 ≤ Q) (hx : 0 < x) : a ∈ box (Q/x) ↔ x*a ∈ box Q := by
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  rw [mem_box (by positivity),mem_box hq,Nat.cast_mul,div_lt_iff₀ hp,← mul_div_assoc,
    le_div_iff₀ hp,mul_comm (a:ℝ)]

lemma rest_scaled (hq : 0 ≤ Q) (hs : s ∈ box Q) :
    rest s t ∈ box (Q/(share s t:ℝ)) := by
  rwa [in_scaled hq (share_pos (pos_box hs)),share_rest]
