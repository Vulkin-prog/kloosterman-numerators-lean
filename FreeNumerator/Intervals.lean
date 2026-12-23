module

public import FreeNumerator.Residues
public import FreeNumerator.AP
public import FreeNumerator.ScalePower

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod RML.ExpSum.Weil

/-- An arbitrary subinterval of the integer dyad (N,2N], possibly empty. -/
structure Segment (N : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ box N
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I

variable {N X L : ℝ} {I : Finset ℕ} {n : ℕ}

theorem Segment.all (N : ℝ) : Segment N (box N) := by
  refine ⟨Subset.refl _,fun i hi j hj k hu hv => mem_Ioc.mpr
    ⟨(mem_Ioc.mp hi).1.trans_le hu,hv.trans (mem_Ioc.mp hj).2⟩⟩

theorem Segment.empty (N : ℝ) : Segment N ∅ := ⟨empty_subset _,by simp⟩

theorem Segment.ap (h : Segment N I) : AP I 1 :=
  ⟨fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one],fun i hi j hj k h1 h2 _ => h.between i hi j hj k h1 h2⟩

namespace Cut

variable {q : ℕ} [NeZero q]

def weight (h : ZMod q) : ℝ := if h = 0 then 1 else (zmodFrequencyDistance h:ℝ)⁻¹

theorem weight_pos (h : ZMod q) : 0 < weight h := by
  unfold weight
  split
  · exact one_pos
  · rename_i hn; have := zmodFrequencyDistance_pos hn; positivity

theorem weight_sum (q : ℕ) [NeZero q] : ∑ h : ZMod q, weight h ≤ 1 + 2 * (1 + Real.log q) := by
  have he (h : ZMod q) : weight h = (if h = 0 then 1 else (0:ℝ)) +
      (if h = 0 then 0 else (zmodFrequencyDistance h : ℝ)⁻¹) := by
    unfold weight
    split <;> simp
  simp_rw [he]
  rw [sum_add_distrib]
  exact add_le_add (by simp) (frequencyReciprocalMass_le_log q)

def kernel (I : Finset ℕ) (h : ZMod q) :=
  (q:ℂ)⁻¹ * ∑ n ∈ I, stdAddChar (h*(n:ZMod q))

def twist (h : ZMod q) (n : ℕ) := stdAddChar (-(h*(n:ZMod q)))

theorem twist_norm (h : ZMod q) (n : ℕ) : ‖twist h n‖ = 1 :=
  by unfold twist; rw [AddChar.norm_apply]

theorem kernel_bound (hi : Segment N I) (hn : 0 ≤ N) (hq : 2*N ≤ (q:ℝ)) (h : ZMod q) :
    ‖kernel I h‖ ≤ weight h := by
  have hp := NeZero.pos q
  rw [kernel,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  by_cases hh : h = 0
  · subst h
    simpa [weight] using (Nat.cast_le.mpr <| card_le_card hi.sub).trans
      ((card_box hn).trans hq)
  · obtain ⟨x,he⟩ := hi.ap.sum (by decide : 0 < 1) (fun n => stdAddChar (h*(n:ZMod q)))
    simp only [mul_one,Nat.cast_add] at he
    rw [he,weight,ite_eq_right hh]
    refine (intervalCharacterKernel_norm_le hh (x:ZMod q) I.card).trans ?_
    have := zmodFrequencyDistance_pos hh
    rw [← div_eq_mul_inv]
    gcongr; linarith

theorem inversion (hi : Segment N I) (hq : ⌊2*N⌋₊ < q) (hn : n ∈ box N) :
    ∑ h : ZMod q, kernel I h * twist h n = if n ∈ I then (1:ℂ) else 0 := by
  have inj (m : ℕ) (hm : m ∈ I) : ((m:ZMod q) - n = 0) ↔ m = n := by
    rw [sub_eq_zero,natCast_eq_natCast_iff]
    exact ⟨fun e => e.eq_of_lt_of_lt ((mem_Ioc.mp (hi.sub hm)).2.trans_lt hq)
      ((mem_Ioc.mp hn).2.trans_lt hq),by rintro rfl; exact Nat.ModEq.refl _⟩
  have he (h : ZMod q) (m : ℕ) :
      stdAddChar (h*(m:ZMod q)) * twist h n = stdAddChar (h*((m:ZMod q)-(n:ZMod q))) := by
    rw [twist,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [kernel,mul_assoc,sum_mul,he,← mul_sum _ _ (q:ℂ)⁻¹]
  rw [sum_comm]
  have hi' (m : ℕ) (hm : m ∈ I) :
      (∑ h : ZMod q, stdAddChar (h*((m:ZMod q)-(n:ZMod q)))) =
        if m = n then (q:ℂ) else 0 := by
    rw [char_orthogonal]
    simp only [inj m hm]
  rw [sum_congr rfl hi']
  have := NeZero.pos q
  by_cases hh : n ∈ I <;> simp [hh]
