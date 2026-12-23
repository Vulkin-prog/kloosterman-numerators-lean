module

public import FreeNumerator.Lists

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace List4
open Axis

def choices (s : Finset Tr) (p : ℕ) := (s.filter (fun t => t.v = p)).image Tr.r

structure Profiles (s : Finset Tr) (U H L : ℝ) : Prop where
  range : 1 ≤ H ∧ H ≤ U ∧ 1 ≤ L
  prime : ∀ t ∈ s, t.v.Prime
  large : ∀ t ∈ s, H < (t.v : ℝ)
  freq : ∀ t ∈ s, (t.h : ℝ) ≤ H
  cop : ∀ t ∈ s, ¬(t.v : ℤ) ∣ t.r
  primes : ((s.image Tr.v).card : ℝ) ≤ 64*U
  diffs : ∀ p : ℕ, ((choices s p).card : ℝ) ≤ 2*L

variable {U H L : ℝ} {s : Finset Tr} {P D : ℤ}
variable (h : Profiles s U H L)

lemma choice_mem {t : Tr} {p : ℕ} (ht : t ∈ s) (hv : t.v = p) : t.r ∈ choices s p :=
  mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hv⟩,rfl⟩

lemma tr_ext {t u : Tr} (ev : t.v = u.v) (er : t.r = u.r) (eh : t.h = u.h) : t = u := by
  cases t; cases u; congr

def freqs (H : ℝ) := Finset.range (⌊H⌋₊+1)

lemma mem_freq {n : ℕ} (hh : 0 ≤ H) : n ∈ freqs H ↔ (n : ℝ) ≤ H := by
  rw [freqs,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hh]

lemma card_freq (hh : 1 ≤ H) : ((freqs H).card : ℝ) ≤ 2*H := by
  rw [freqs,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ H by linarith)]

include h

theorem Profiles.subset {s' : Finset Tr} (hs : s' ⊆ s) : Profiles s' U H L :=
  ⟨h.range,fun t ht => h.prime t (hs ht),fun t ht => h.large t (hs ht),
    fun t ht => h.freq t (hs ht),fun t ht => h.cop t (hs ht),
    (Nat.cast_le.mpr <| card_le_card (image_mono _ hs)).trans h.primes,
    fun p => (Nat.cast_le.mpr <| card_le_card (image_mono Tr.r (filter_subset_filter _ hs))).trans
      (h.diffs p)⟩

lemma Profiles.card : (s.card : ℝ) ≤ U * H * (L^3 * 256) := by
  obtain ⟨hH,hU,hL⟩ := h.range
  have hh : 0 < H := by linarith
  have hu := hh.trans_le hU
  have hl : 0 < L := by linarith
  have hc : (s.card : ℝ) ≤ (64*U)*((2*L)*(2*H)) := by
    refine count_fibers_le Tr.v (fun t ht => mem_image_of_mem _ ht) h.primes
      (by positivity) ?_
    intro p hp
    refine card_le_image_pair Tr.r Tr.h ?_ ?_ ?_ (h.diffs p) (card_freq hH)
    · exact fun t ht => choice_mem (mem_filter.mp ht).1 (mem_filter.mp ht).2
    · exact fun t ht => (mem_freq hh.le).mpr (h.freq _ (mem_filter.mp ht).1)
    · exact fun t ht u hu => tr_ext ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
  exact hc.trans (by
    calc
      _ = U * H * (L * 256) := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hL (by decide))

omit h in
lemma at_prime_nonzero {p : ℕ} {a : ZMod p} (ha : a ≠ 0) {t : Tr}
    (ht : t ∈ fib s (atPrime P D) p a) :
    t ∈ s ∧ t.v = p ∧ ¬(p : ℤ) ∣ D ∧ (val P D t : ZMod p) = a := by
  obtain ⟨ht,e⟩ := mem_filter.mp ht
  unfold atPrime at e
  split at e
  · rename_i h
    exact ⟨ht,h.1,h.2,e⟩
  · exact (ha e.symm).elim

lemma Profiles.residue (p : ℕ) (a : ZMod p) (ha : a ≠ 0) :
    ((fib s (atPrime P D) p a).card : ℝ) ≤ L^3 * 256 := by
  have hl := h.range.2.2
  have hlo : 0 < L := by linarith
  refine le_trans (count_inj Tr.r ?_ ?_ (h.diffs p)) ?_
  · intro t ht
    obtain ⟨ht,hv,_⟩ := at_prime_nonzero ha ht
    exact choice_mem ht hv
  · intro t ht u hu er
    obtain ⟨ht,hv,hd,et⟩ := at_prime_nonzero ha ht
    obtain ⟨hu,hv',_,eu⟩ := at_prime_nonzero ha hu
    have hp : p.Prime := hv ▸ h.prime _ ht
    let : Fact p.Prime := ⟨hp⟩
    have hn : (t.r : ZMod p) ≠ 0 := by
      rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,← hv]
      exact h.cop _ ht
    have hd' : (D : ZMod p) ≠ 0 := by rwa [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he := et.trans eu.symm
    unfold val at he
    rw [← er] at he
    push_cast at he
    have he' := mul_left_cancel₀ hd' (add_left_cancel (mul_left_cancel₀ hn he))
    have ht' : t.h < p := by
      rw [← hv]; exact_mod_cast (h.freq _ ht).trans_lt (h.large _ ht)
    have hu' : u.h < p := by
      rw [← hv']; exact_mod_cast (h.freq _ hu).trans_lt (h.large _ hu)
    exact tr_ext (hv.trans hv'.symm) er
      (((ZMod.natCast_eq_natCast_iff ..).mp he').eq_of_lt_of_lt ht' hu')
  · nlinarith [le_self_pow₀ hl (by decide : 3 ≠ 0)]
