module

public import FreeNumerator.Sampling

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod PrimeVariance

namespace Sample
variable {a b : ℕ} {B H R : ℝ} {c : ZMod b}

def alpha (c : ZMod b) (a : ℕ) (k : ℤ) (i : ℕ) :=
  ((k + i : ℤ):ℝ) * ((c*(a:ZMod b)⁻¹).val : ℝ) / b

theorem alpha_grid (hb : 0 < b) (c : ZMod b) (a : ℕ) (k : ℤ) (i : ℕ) :
    ∃ z : ℤ, (b:ℝ) * alpha c a k i = z := by
  refine ⟨(k+i)*(c*(a:ZMod b)⁻¹).val,?_⟩
  rw [alpha,mul_div_cancel₀ _ (by positivity),Int.cast_mul,Int.cast_natCast]

theorem alpha_phase (hb : 0 < b) (c : ZMod b) (a : ℕ) (k : ℤ) (i : ℕ) (r : ℤ) :
    phase (r * alpha c a k i) =
      ch b ((r:ZMod b) * ((k:ZMod b)+i) * (c*(a:ZMod b)⁻¹)) := by
  let : NeZero b := ⟨hb.ne'⟩
  have he := ch_int hb (r * (k+i) * (c*(a:ZMod b)⁻¹).val)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,natCast_zmod_val] at he
  rw [he,e,alpha]
  push_cast
  ring_nf

def diffs (H : ℝ) := (band H).filter (· ≠ 0)

def site (c : ZMod b) (a : ℕ) (j m : ℤ) := (a : ZMod b) * m = c*j

def vis (c : ZMod b) (a : ℕ) (B R : ℝ) (j : ℤ) := ∃ m ∈ band (2*B/R), site c a j m

def D (B H R : ℝ) (c : ZMod b) (a : ℕ) : ℝ := 1 +
  ∑ j ∈ diffs H, ∑ m ∈ band (2*B/R), if site c a j m then (1:ℝ) else 0

lemma Dpos (B H R : ℝ) (c : ZMod b) (a : ℕ) : 0 ≤ D B H R c a := by
  unfold D; positivity

theorem nearby (hb : 0 < b) (hb' : (b:ℝ) ≤ 2*B) (ha : a.Coprime b) (hr : 0 < R)
    {k : ℤ} {i j : ℕ} (h : near R (alpha c a k i) (alpha c a k j)) :
    ∃ m ∈ band (2*B/R), site c a ((i:ℤ)-j) m := by
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨l,hl⟩ := h
  let v := c*(a:ZMod b)⁻¹
  let m := ((i:ℤ)-j)*v.val - (b:ℤ)*l
  have h0 : 0 < (b:ℝ) := by exact_mod_cast hb
  refine ⟨m,?_,?_⟩
  · have he : (m:ℝ) = b * (alpha c a k i - alpha c a k j - l) := by
      unfold m alpha v
      push_cast; field_simp; ring
    have := h0.trans_le hb'
    rw [band_iff (div_nonneg this.le hr.le),le_div_iff₀ hr,he,abs_mul,abs_of_pos h0,
      mul_assoc,mul_comm _ R]
    exact (mul_le_of_le_one_right h0.le hl.le).trans hb'
  · unfold site m v
    push_cast
    rw [natCast_zmod_val,natCast_self,zero_mul,sub_zero]
    have hu := (isUnit_iff_coprime ..).mpr ha
    linear_combination c * ((i:ZMod b)-j) * mul_inv_of_unit _ hu

theorem crowd (hb : 0 < b) (hb' : (b:ℝ) ≤ 2*B) (ha : a.Coprime b) (hr : 0 < R)
    (hh : 0 ≤ H) (c : ZMod b) (k : ℤ) :
    Crowd (freqs H) (alpha c a k) R (D B H R c a) := by
  intro i hi
  let T := (freqs H).filter fun j => near R (alpha c a k i) (alpha c a k j)
  let V := (diffs H).filter (vis c a B R)
  have he : ((T.filter (· = i)).card : ℝ) ≤ 1 := by
    norm_cast
    exact card_le_one.mpr (fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine count_or (· = i) he (count_inj (fun j => (i:ℤ)-j) ?_ ?_ (t := V) ?_)
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(band_iff hh).mpr ?_,by omega⟩,nearby hb hb' ha hr hn⟩
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
    constructor <;> linarith [(mem_freq hh).mp hi,(mem_freq hh).mp hj,
      Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  · intros; omega
  · unfold V
    rw [← sum_boole]
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i h
      obtain ⟨m,hm,he⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun m => if site c a j m then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hm)
      rw [ite_eq_left he]
    · positivity
