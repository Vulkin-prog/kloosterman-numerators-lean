module

public import FreeNumerator.Trials

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Bands
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}


lemma many_in_strip (hk : k ∈ many D w q r) : k ∈ strip q w.ξ (highSet D q) r :=
  (mem_filter.mp hk).1

lemma many_le (hk : k ∈ many D w q r) : k < q :=
  mem_range.mp (mem_filter.mp (mem_filter.mp (many_in_strip hk)).1).1

def cap (P Q H : ℝ) := min (P/Q) H⁻¹
lemma cap_pos (hp : 0 < P) (hq : 0 < Q) (hh : 0 < H) : 0 < cap P Q H :=
  lt_min (by positivity) (by positivity)

def index (w : Trial) (q : ℕ) (r : ℕ × Bool) (i : ℕ) :=
  ((round (q*w.ξ)+start r+i:ℤ):ZMod q).val
def used (D : ℝ) (w : Trial) (q : ℕ) (r : ℕ × Bool) (i : ℕ) :=
  index w q r i ∈ many D w q r ∧ spot q w.ξ (index w q r i) r = i

lemma index_spot (hk : k ∈ many D w q r) :
    index w q r (spot q w.ξ k r) = k := by
  rw [index,shift_eq (many_in_strip hk),val_natCast_of_lt (many_le hk)]

lemma used_spot (hk : k ∈ many D w q r) : used D w q r (spot q w.ξ k r) :=
  by rw [used,index_spot hk]; exact ⟨hk,rfl⟩

def translated (D C : ℝ) (z : ℕ → Trial) (r : ℕ × Bool) : Block where
  c q := (z q).c
  k q := round (q*(z q).ξ) + start r
  γ q i := if used D (z q) q r i then
      (C:ℂ)⁻¹ * waveWeight q (z q).ξ (z q).J (index (z q) q r i) else 0

lemma valid (hf : Family Q M N P z) (hp : 0 < P) (hq : 0 < Q) (D : ℝ) (r : ℕ × Bool) :
    (translated D (cap P Q (width r)) z r).Valid Q (width r) := by
  have hw := width_pos r; have hC := cap_pos hp hq (by positivity : 0 < (width r:ℝ))
  refine ⟨fun q h => (hf.ok q h).cop,?_,?_⟩
  · intro q h i _
    simp only [translated]
    split
    · rename_i hu
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,
        inv_mul_le_iff₀ hC,mul_one]
      exact le_min ((weight_card (pos_box h) (hf.short q h) ..).trans
        (div_le_div_of_nonneg_left hp.le hq ((mem_box hq.le).mp h).1.le))
          (strip_weight (pos_box h) (hf.ok q h).second (many_in_strip hu.1))
    · rw [norm_zero]; norm_num
  · intro q _ i _ hn
    simp only [translated] at hn ⊢
    split at hn
    · rename_i hu
      have hh := shift_eq (many_in_strip hu.1)
      rw [hu.2] at hh
      rw [ng_eq_gcd hh]
      exact Nat.cast_le.mpr (mem_filter.mp hu.1).2
    · contradiction

theorem translate_sum (D : ℝ) (z : ℕ → Trial) (r : ℕ × Bool) (β : ℕ → ℂ) (q : ℕ)
    (hC : 0 < T) :
    portion β (z q) q (many D (z q) q r) = (T:ℂ) *
      rowSum (translated D T z r) (fun s _ => (z s).I) (width r) β q := by
  rw [rowSum,mul_sum]
  have hu (i : ℕ) (_ : i ∈ freqs (width r)) (h : (T:ℂ) *
      ((translated D T z r).γ q i * Ksum β q ((translated D T z r).num q i) (z q).I) ≠ 0) :
      used D (z q) q r i := by
    by_contra ht; simp [translated,ht] at h
  rw [← sum_filter_of_ne hu]
  refine sum_bij' (fun k _ => spot q (z q).ξ k r) (fun i _ => index (z q) q r i)
    (fun k hk => mem_filter.mpr ⟨(mem_freq (by positivity)).mpr
      (Nat.cast_le.mpr (spot_info (many_in_strip hk)).1.le),used_spot hk⟩)
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hk => index_spot hk)
    (fun _ hi => (mem_filter.mp hi).2.2) ?_
  intro k hk
  have he : Ksum β q ((translated D T z r).num q (spot q (z q).ξ k r)) (z q).I =
      Ksum β q (((z q).c:ℤ)*k) (z q).I := by
    simp only [Ksum,Block.num,translated,Int.cast_mul,shift_eq (many_in_strip hk),Int.cast_natCast]
  rw [he]
  simp only [translated,ite_eq_left (used_spot hk),index_spot hk,← mul_assoc,
    mul_inv_cancel₀ (show (T:ℂ) ≠ 0 by exact_mod_cast hC.ne'),one_mul]
