module

public import FreeNumerator.UnitSieve

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod

variable {q d e a v n g : ℕ} {N : ℝ} {I : Finset ℕ}

theorem reduce_ch (he : 0 < e) (hd : 0 < d) (z : ZMod (e*d)) :
    ch (e*d) ((e:ZMod (e*d))*z) =
      ch d (castHom (dvd_mul_left ..) (ZMod d) z) := by
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (e*d) := ⟨(Nat.mul_pos he hd).ne'⟩
  rw [ch_std,ch_std,cast_char]

theorem reduce_phase (he : 0 < e) (hd : 0 < d) (v n : ℕ) :
    recPhase (e*d) ((e*v:ℕ):ZMod (e*d)) n =
      if n.Coprime e then recPhase d (v:ZMod d) n else 0 := by
  by_cases hn : n.Coprime (e*d)
  · obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hn
    rw [recPhase,ite_eq_left hn,ite_eq_left h1,recPhase,ite_eq_left h2,
      Nat.cast_mul,mul_assoc,reduce_ch he hd,map_mul,map_natCast,inv_map _ (unit_nat hn),map_natCast]
  rw [recPhase,ite_eq_right hn]
  split
  · rename_i h
    exact (ite_eq_right (fun k : n.Coprime d => hn (h.mul_right k))).symm
  · rfl

theorem denom_phase (hq : 0 < q) (a n : ℕ) :
    recPhase q (a:ZMod q) n =
      if n.Coprime (q.gcd a) then recPhase (denom q a) (numer q a) n else 0 := by
  have he := Nat.gcd_pos_of_pos_left a hq
  have hh := reduce_phase he (den_pos hq a) (numer q a) n
  have h1 : q.gcd a * denom q a = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h2 : q.gcd a * numer q a = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  rw [h1,h2] at hh
  exact hh

def restrictSeq (β : ℕ → ℂ) (g n : ℕ) := β (g*n)
def shrink (N : ℝ) (I : Finset ℕ) (g : ℕ) := (box (N/g)).filter fun m => g*m ∈ I

lemma Segment.shrink (hi : Segment N I) (hn : 0 ≤ N) (hg : 0 < g) :
    Segment (N/g) (FreeNumerator.shrink N I g) := by
  refine ⟨filter_subset ..,?_⟩
  intro i hi' j hj' k hk hk'
  have hu := hi.between _ (mem_filter.mp hi').2 _ (mem_filter.mp hj').2 (g*k)
    (Nat.mul_le_mul_left g hk) (Nat.mul_le_mul_left g hk')
  exact mem_filter.mpr ⟨(in_scaled hn hg).mpr (hi.sub hu),hu⟩

theorem sum_shrink {M : Type*} [AddCommMonoid M] (hi : I ⊆ box N)
    (hn : 0 ≤ N) (hg : 0 < g) (f : ℕ → M) :
    ∑ n ∈ I with g ∣ n, f n = ∑ m ∈ shrink N I g, f (g*m) := by
  symm
  refine sum_bij' (fun m _ => g*m) (fun n _ => n/g)
    (fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right ..⟩)
    ?_ (fun _ _ => Nat.mul_div_cancel_left _ hg)
    (fun _ hh => Nat.mul_div_cancel' (mem_filter.mp hh).2) (fun _ _ => rfl)
  intro n hh
  obtain ⟨hh,hg'⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨(in_scaled hn hg).mpr (by rw [Nat.mul_div_cancel' hg']; exact hi hh),
    by rw [Nat.mul_div_cancel' hg']; exact hh⟩

theorem rescale_phase (hd : 0 < d) (hg : g.Coprime d) (a m : ℕ) :
    recPhase d a (g*m) =
      recPhase d (((a:ZMod d)*(g:ZMod d)⁻¹).val:ℕ) m := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [natCast_zmod_val]
  by_cases hm : m.Coprime d
  · rw [recPhase,ite_eq_left (hg.mul_left hm),recPhase,ite_eq_left hm,Nat.cast_mul,
      inv_times (unit_nat hg) (unit_nat hm),mul_assoc]
  · rw [recPhase,ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.mp h).2),
      recPhase,ite_eq_right hm]

