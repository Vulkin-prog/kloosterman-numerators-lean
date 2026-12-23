module

public import FreeNumerator.Candidates

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4
variable {U H R : ℝ} {S : Finset Tr} {z z' : List4}

def exceptional (z : List4) := ∃ t ∈ parts z, G z = (t.h:ℤ)* F z

def LeftHit (z : List4) := G z = (z.1.1.h:ℤ)* F z ∨ G z = (z.1.2.h:ℤ)* F z

lemma swap_hits (h : exceptional z) (hl : ¬ LeftHit z) : LeftHit z.swap := by
  have he (f : Tr → ℤ) : form f z.swap = -(form f z) := by
    simp only [form,Prod.fst_swap,Prod.snd_swap]; ring
  have hf : F z.swap = -F z := he _
  have hg : G z.swap = -G z := he _
  rw [LeftHit,hg,hf,mul_neg,mul_neg,neg_inj,neg_inj]
  obtain ⟨t,ht,ht'⟩ := h
  simp only [parts,mem_insert,mem_singleton] at ht
  rcases ht with e|e|e|e <;> subst t
  · exact (hl (Or.inl ht')).elim
  · exact (hl (Or.inr ht')).elim
  · exact Or.inl ht'
  · exact Or.inr ht'

theorem swap_lists (hz : z ∈ lists S) : z.swap ∈ lists S := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_quads.mpr (mem_quads.mp hs).symm,Eq.symm hc⟩

namespace Window
variable (h : Window S U H R)
include h

theorem determined_last (hz : z ∈ lists S) (hz' : z' ∈ lists S)
    (he : first3 z = first3 z') (hv : z.2.2.v = z'.2.2.v) (j : ℕ)
    (hj : G z = (j:ℤ) * F z) (hj' : G z' = (j:ℤ) * F z') : z = z' := by
  have hr := last_r (mem_filter.mp hz).2 (mem_filter.mp hz').2 he
  have hz0 := h.nz _ (last_mem hz')
  obtain ⟨⟨h₁,h₂⟩,h₃,_⟩ := mem_quads.mp (mem_filter.mp hz').1
  have hp : (z'.1.1.v : ℤ) ≠ 0 := by exact_mod_cast (h.prime _ h₁).ne_zero
  have hq : (z'.1.2.v : ℤ) ≠ 0 := by exact_mod_cast (h.prime _ h₂).ne_zero
  have hu : (z'.2.1.v : ℤ) ≠ 0 := by exact_mod_cast (h.prime _ h₃).ne_zero
  refine ext he (tr_ext hv hr ?_)
  apply Int.ofNat_injective
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hp) hq) hu)
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  unfold G F form at hj hj'
  dsimp only at hj hj'
  rw [ha,hb,hv,hr] at hj
  linear_combination hj' - hj

lemma hits_fixed (j : (Tr × Tr) × Tr → ℕ) {T : Finset List4} (hs : T ⊆ lists S)
    (hh : ∀ z ∈ T, G z = (j (first3 z) : ℤ) * F z) :
    (T.card : ℝ) ≤ (384*U*R*H)^3 * (64*U) := by
  have hu := h.upos
  refine count_fibers_le first3 (fun z hz => first_mem (hs hz)) h.first_card
    (by positivity) ?_
  intro y _
  refine count_inj (fun z => z.2.2.v) ?_ ?_ h.vs
  · exact fun z hz => mem_image_of_mem _ (last_mem (hs (mem_filter.mp hz).1))
  intro z hz z' hz' hev
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  obtain ⟨hz',e'⟩ := mem_filter.mp hz'
  exact h.determined_last (hs hz) (hs hz') (e.trans e'.symm) hev (j y)
    (by rw [← e]; exact hh _ hz) (by rw [← e']; exact hh _ hz')

lemma hits_left {T : Finset List4} (hs : T ⊆ lists S) (he : ∀ z ∈ T, LeftHit z) :
    (T.card : ℝ) ≤ (384*U*R*H)^3 * (64*U) + (384*U*R*H)^3 * (64*U) := by
  refine count_or (fun z : List4 => G z = (z.1.1.h:ℤ)* F z) ?_ ?_
  · exact h.hits_fixed (fun y => y.1.1.h) ((filter_subset ..).trans hs)
      (fun z hz => (mem_filter.mp hz).2)
  · exact h.hits_fixed (fun y => y.1.2.h) ((filter_subset ..).trans hs)
      (fun z hz => (he z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)

theorem exceptional_count {T : Finset List4} (hs : T ⊆ lists S)
    (he : ∀ z ∈ T, exceptional z) :
    (T.card : ℝ) ≤ 2^34 * U^4 * R^3 * H^3 := by
  have hl := h.hits_left ((filter_subset LeftHit T).trans hs)
    (fun z hz => (mem_filter.mp hz).2)
  let W := T.filter (fun z => ¬LeftHit z)
  have he' : (W.image Prod.swap) ⊆ lists S := by
    intro z hz
    obtain ⟨z,hw,rfl⟩ := mem_image.mp hz
    exact swap_lists (hs (mem_filter.mp hw).1)
  have hh := h.hits_left he' (by
    intro z hz
    obtain ⟨z,hw,rfl⟩ := mem_image.mp hz
    exact swap_hits (he _ (mem_filter.mp hw).1) (mem_filter.mp hw).2)
  rw [card_image_of_injective _ Prod.swap_injective] at hh
  refine (count_or LeftHit hl hh).trans ?_
  have hu := h.upos
  have hv := h.rpos
  have hw := h.hpos
  calc
    _ = (384^3*256:ℝ) * U^4 * R^3 * H^3 := by ring
    _ ≤ _ := by gcongr; norm_num
