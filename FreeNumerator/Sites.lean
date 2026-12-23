module

public import FreeNumerator.Cluster

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

variable {a b d : ℕ} {S : Finset ℕ} {X A B H R L : ℝ}

/-- Count a single congruence class, allowing a last incomplete period. -/
theorem one_class (hd : 0 < d) (hx : 0 ≤ X) (h : ∀ a ∈ S, (a : ℝ) ≤ X)
    (hu : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD d]) : (S.card : ℝ) ≤ 1 + X/d := by
  refine count_inj (fun a => a/d) (t := range (⌊X/d⌋₊+1)) ?_ ?_ ?_
  · intro a ha
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),
      ← Nat.cast_mul]
    exact (Nat.cast_le.mpr <| Nat.div_mul_le_self a d).trans (h a ha)
  · intro a ha b hb he
    have hh : a % d = b % d := hu a ha b hb
    exact (Nat.div_add_mod a d).symm.trans (by rw [he,hh,Nat.div_add_mod])
  · rw [card_range,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_right (Nat.floor_le (by positivity)) _

theorem band_len (h : 0 ≤ X) : ((band X).card : ℝ) ≤ 1 + 2*X := by
  rw [band,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Nat.floor_le h]

namespace Sample

variable {c : ZMod b} {i j m : ℤ}

lemma site_unique (hb : 0 < b) (hc : IsUnit c) {u v : ℕ}
    (hu : site c u j m) (hv : site c v j m) : u ≡ v [MOD b / ng b j] := by
  have he : (j:ZMod b)*u = (j:ZMod b)*v := by
    apply hc.mul_left_cancel
    unfold site at hu hv
    linear_combination (v:ZMod b)*hu - (u:ZMod b)*hv
  apply Nat.ModEq.cancel_left_div_gcd hb
  apply (natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  rcases Int.natAbs_eq j with e|e
  · rw [e,Int.cast_natCast] at he
    exact he
  · rw [e,Int.cast_neg,Int.cast_natCast,neg_mul,neg_mul,neg_inj] at he
    exact he

theorem site_count (ha : 0 ≤ A) (hb : 0 < B) (h : b ∈ box B)
    (hc : IsUnit c) (j m : ℤ) :
    (∑ a ∈ box A, if site c a j m then (1:ℝ) else 0) ≤
    (1+2*A/B) * ng b j := by
  have h1 := (mem_box hb.le).mp h
  have hb' := hb.trans h1.1
  have hn := pos_box h
  have hg := ng_pos hn j
  have hn' : 1 ≤ (ng b j:ℝ) := by exact_mod_cast hg
  have hd : ng b j ∣ b := Nat.gcd_dvd_left ..
  rw [sum_boole]
  have hw : 0 < b / ng b j := Nat.div_pos (Nat.le_of_dvd hn hd) hg
  refine (one_class hw (by positivity : 0 ≤ 2*A) (fun _ hx => le_box ha (mem_filter.mp hx).1)
    (fun _ hx _ hy => site_unique hn hc (mem_filter.mp hx).2 (mem_filter.mp hy).2)).trans ?_
  rw [Nat.cast_div_charZero hd,div_div_eq_mul_div, mul_div_right_comm,add_mul,one_mul]
  exact add_le_add hn' (mul_le_mul_of_nonneg_right (by gcongr; exact h1.1.le) (by positivity))

theorem double_site (hL : Scale X L) (ha : 0 ≤ A) (hb : 0 < B) (hj : j ≠ 0)
    (hj' : |(j : ℝ)| ≤ X) (m : ℤ) (c : (b : ℕ) → ZMod b)
    (hc : ∀ b ∈ box B, IsUnit (c b)) :
    ∑ a ∈ box A, ∑ b ∈ box B, (if site (c b) a j m then (1:ℝ) else 0) ≤
      (1+2*A/B) * (L*(2*B)) := by
  rw [sum_comm]
  refine (sum_le_sum fun b h => site_count ha hb h (hc _ h) j m).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_ng (fun b h => ⟨pos_box h,le_box hb.le h⟩)
    (by positivity) hj).trans (mul_le_mul_of_nonneg_right (hL.tau_low hj') (by positivity)))
    (by positivity)


def E (A B H R : ℝ) := 1 + (1+B/A)*H/R + (1/A+1/B)*H

theorem Eone (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ H) (hr : 0 ≤ R) :
    1 ≤ E A B H R := by
  unfold E
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma arithmetic (ha : 0 < A) (hb : 0 < B) (hh : 0 ≤ H) (hr : 0 < R) (hl : 1 ≤ L) :
    2*A*(2*B) + 3*H*((1+2*(2*B/R))*((1+2*A/B)*(L*(2*B)))) ≤
      48 * L * (A*B * E A B H R) := by
  have hL : 0 < L := by linarith
  calc
    _ ≤ 2*A*(2*B)*L + 3*H*((1+2*(2*B/R))*((1+2*A/B)*(L*(2*B)))) :=
      add_le_add_left (le_mul_of_one_le_right (by positivity) hl) _
    _ ≤ _ := by
      unfold E
      field_simp
      ring_nf
      gcongr <;> norm_num

/-- Average occupancy (4.7). The summation of the gcd is done over b. -/
theorem spacing (hL : Scale X L) (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (hh : 1 ≤ H) (hx : H ≤ X) (c : (b : ℕ) → ZMod b) (hc : ∀ b ∈ box B, IsUnit (c b)) :
    ∑ a ∈ box A, ∑ b ∈ box B, D B H R (c b) a ≤ 48 * L * (A*B * E A B H R) := by
  have hl := hL.pos; have hh' : 0 ≤ H := zero_le_one.trans hh
  unfold D
  simp_rw [sum_add_distrib]
  refine le_trans (add_le_add ?_ ?_) (arithmetic ha hb hh' hr hL.one)
  · simp only [sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul (card_box ha.le) (card_box hb.le) (by positivity) (by positivity)
  simp_rw [sum_comm (t := diffs H) (s := box B)]
  rw [sum_comm]
  have hc' : ((diffs H).card : ℝ) ≤ 3*H :=
    (Nat.cast_le.mpr <| card_filter_le ..).trans (band_card hh)
  refine le_trans (sum_pos_bound ?_) (mul_le_mul_of_nonneg_right hc' (by positivity))
  intro j hj
  simp_rw [sum_comm (t := band (2*B/R)) (s := box B)]
  rw [sum_comm]
  refine le_trans (sum_pos_bound ?_) (mul_le_mul_of_nonneg_right (band_len (by positivity))
    (by positivity))
  intro m _
  exact double_site hL ha.le hb (mem_filter.mp hj).2
    (((band_iff hh').mp (mem_filter.mp hj).1).trans hx) m c hc
