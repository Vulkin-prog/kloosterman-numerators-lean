module

public import FreeNumerator.Off

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


def ratio (x y a b u v n : ℕ) :=
  ((left x y a u : ℤ) - right x y b v) / n

lemma ratio_unique (hn : 0 < n) (he : (left x y a u:ℤ)-right x y b v = r*n) :
    ratio x y a b u v n = r := by
  rw [ratio,he,Int.mul_ediv_cancel _ (by positivity)]

lemma get_eq (hm : meetAt (x*a) u (y*b) v n) :
    n.Coprime (w x y) ∧
    (left x y a u:ℤ)-right x y b v = ratio x y a b u v n * n := by
  have hc := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hm.1).1).1
  have hd := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hm.2.1).1).1
  have he : g x y * right x y b v ≡ g x y * left x y a u [MOD n] := by
    rw [link_l,link_r]; exact hm.2.2.symm
  have hcg : n.Coprime (g x y) := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left ..) hc
  have hh := Nat.modEq_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime hcg he)
  exact ⟨cop_w.mpr ⟨hc,hd⟩,(Int.ediv_mul_cancel hh).symm⟩

theorem Safe.meet (h : Safe x y a b u v) (hx : 0 < x)
    (he : (left x y a u:ℤ)-right x y b v = r*n) (hn : n.Coprime (w x y)) :
    meetAt (x*a) u (y*b) v n := by
  obtain ⟨_,⟨ha,hu⟩,hb,hv⟩ := h.difference hx he
  obtain ⟨h1,h2⟩ := cop_w.mp hn
  refine ⟨(h1.mul_right ha).mul_right hu,(h2.mul_right hb).mul_right hv,?_⟩
  have hs : right x y b v ≡ left x y a u [MOD n] := Nat.modEq_iff_dvd.mpr
    (by rw [he]; exact dvd_mul_left ..)
  rw [← link_l x y,← link_r x y]
  exact hs.symm.mul_left (g x y)

lemma Safe.nz (h : Safe x y a b u v) (hu : u.Prime)
    (he : (left x y a u:ℤ)-right x y b v = r*n) : r ≠ 0 := by
  intro hr
  rw [hr,zero_mul,sub_eq_zero,Int.ofNat_inj] at he
  apply (safe.mp h).2.ne hu
  rw [← link_l x y,← link_r x y,he]

lemma scale_diff (he : (left x y a u:ℤ)-right x y b v = r*n) :
    ((x*a*u:ℕ):ℝ)-((y*b*v:ℕ):ℝ) = (g x y:ℝ)*(r:ℝ)*n := by
  have hh : (left x y a u:ℝ)-right x y b v = (r:ℝ)*n := by exact_mod_cast he
  rw [← link_l x y,← link_r x y,Nat.cast_mul,Nat.cast_mul,← mul_sub,hh,mul_assoc]

lemma ratio_bound (h : Stage d P X Q N H U R) (hx : 0 < x)
    (ha : x*a ∈ box Q) (hb : y*b ∈ box Q) (hu : u ∈ P) (hv : v ∈ P)
    (hn : n ∈ box N) (he : (left x y a u:ℤ)-right x y b v = r*n) :
    |(r:ℝ)| ≤ R / g x y := by
  have hg : 0 < (g x y:ℝ) := by exact_mod_cast gpos hx
  have hq := h.qp; have hp := h.up
  have hh {l j : ℕ} (hl : l ∈ box Q) (hj : j ∈ P) : ((l*j:ℕ):ℝ) ≤ R*N := by
    rw [Nat.cast_mul]
    exact (mul_le_mul (le_box hq.le hl) (h.amp.small _ hj) (by positivity)
      (by positivity)).trans (le_trans (le_of_eq (by ring)) h.diff)
  have he' := congrArg abs (scale_diff he)
  simp only [abs_mul,abs_of_pos hg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at he'
  have ht : |((x*a*u:ℕ):ℝ)-((y*b*v:ℕ):ℝ)| ≤ R*N :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (hh ha hu),
      (sub_le_self _ (by positivity)).trans (hh hb hv)⟩
  rw [le_div_iff₀ hg,mul_comm]
  apply le_of_mul_le_mul_right _ h.np
  exact (mul_le_mul_of_nonneg_left ((mem_box h.np.le).mp hn).1.le
    (by positivity : 0 ≤ (g x y:ℝ)*|(r:ℝ)|)).trans (he' ▸ ht)

