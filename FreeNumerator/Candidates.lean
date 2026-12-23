module

public import FreeNumerator.CompletedRow

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4

structure Window (S : Finset Tr) (U H R : ℝ) : Prop where
  range : 1 ≤ H ∧ H ≤ U ∧ 1 ≤ R
  prime : ∀ t ∈ S, t.v.Prime
  large : ∀ t ∈ S, H < (t.v : ℝ)
  small : ∀ t ∈ S, (t.v : ℝ) ≤ 64*U
  freq : ∀ t ∈ S, (t.h : ℝ) ≤ H
  rad : ∀ t ∈ S, |(t.r : ℝ)| ≤ R
  nz : ∀ t ∈ S, t.r ≠ 0

def band (R : ℝ) : Finset ℤ := Icc (-⌊R⌋₊ : ℤ) ⌊R⌋₊

lemma band_iff {R : ℝ} (hR : 0 ≤ R) {r : ℤ} : r ∈ band R ↔ |(r : ℝ)| ≤ R := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,← Nat.le_floor_iff hR,
    ← Int.ofNat_le,Int.natCast_natAbs,abs_le,band,mem_Icc]

lemma band_card {R : ℝ} (hR : 1 ≤ R) : ((band R).card : ℝ) ≤ 3*R := by
  rw [band,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Nat.floor_le (zero_le_one.trans hR)]

def collides (z : List4) := z.1.1.r+z.1.2.r = z.2.1.r+z.2.2.r
def lists (S : Finset Tr) := (quads S).filter collides

def first3 (z : List4) := (z.1,z.2.1)
def start3 (S : Finset Tr) := (S ×ˢ S) ×ˢ S

namespace Window
variable {U H R : ℝ} {S : Finset Tr} {z z' : List4}

lemma last_r (hz : collides z) (hz' : collides z') (he : first3 z = first3 z') :
    z.2.2.r = z'.2.2.r := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  unfold collides at hz hz'
  rw [h1,h2] at hz
  exact add_left_cancel (hz.symm.trans hz')

lemma first_mem (hz : z ∈ lists S) : first3 z ∈ start3 S := by
  obtain ⟨⟨ha,hb⟩,hc,_⟩ := mem_quads.mp (mem_filter.mp hz).1
  exact mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩

lemma last_mem (hz : z ∈ lists S) : z.2.2 ∈ S :=
  (mem_quads.mp (mem_filter.mp hz).1).2.2

lemma ext (he : first3 z = first3 z') (hl : z.2.2 = z'.2.2) : z = z' :=
  Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 hl)

variable (h : Window S U H R)
include h

theorem hpos : 0 < H := zero_lt_one.trans_le h.range.1
theorem upos : 0 < U := h.hpos.trans_le h.range.2.1
theorem rpos : 0 < R := zero_lt_one.trans_le h.range.2.2

theorem vs : ((S.image Tr.v).card : ℝ) ≤ 64*U := by
  have hu := h.upos
  have hsub : S.image Tr.v ⊆ Ioc 0 ⌊64*U⌋₊ := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_Ioc.mpr ⟨(h.prime t ht).pos,Nat.le_floor (h.small _ ht)⟩
  refine (Nat.cast_le.mpr <| card_le_card hsub).trans ?_
  rw [Nat.card_Ioc,Nat.sub_zero]
  exact Nat.floor_le (by positivity)

theorem card : (S.card : ℝ) ≤ 384*U*R*H := by
  have hu := h.upos
  have hh := h.hpos
  have hr := h.rpos
  refine le_trans (count_fibers_le Tr.v (fun t ht => mem_image_of_mem _ ht)
    h.vs (by positivity : 0 ≤ (3*R)*(2*H)) ?_) (by apply le_of_eq; ring)
  intro v hv
  refine card_le_image_pair Tr.r Tr.h ?_ ?_ ?_ (band_card h.range.2.2) (card_freq h.range.1)
  · exact fun t ht => (band_iff hr.le).mpr (h.rad t (mem_filter.mp ht).1)
  · exact fun t ht => (mem_freq hh.le).mpr (h.freq t (mem_filter.mp ht).1)
  · exact fun t ht s hs => tr_ext ((mem_filter.mp ht).2.trans (mem_filter.mp hs).2.symm)

theorem first_card : ((start3 S).card : ℝ) ≤ (384*U*R*H)^3 := by
  rw [start3,card_product,card_product,Nat.cast_mul,Nat.cast_mul,← sq,← pow_succ]
  exact pow_le_pow_left₀ (by positivity) h.card _

theorem lists_card : ((lists S).card : ℝ) ≤ 2^34 * U^4 * R^3 * H^4 := by
  have hu := h.upos
  have hh := h.hpos
  have hr := h.rpos
  refine le_trans (count_fibers_le first3 (fun _ hz => first_mem hz)
    h.first_card (by positivity : 0 ≤ (64*U)*(2*H)) ?_) ?_
  · intro y hy
    refine card_le_image_pair (fun z => z.2.2.v) (fun z => z.2.2.h) ?_ ?_ ?_
      h.vs (card_freq h.range.1)
    · exact fun z hz => mem_image_of_mem _ (last_mem (mem_filter.mp hz).1)
    · exact fun z hz => (mem_freq hh.le).mpr (h.freq _ (last_mem (mem_filter.mp hz).1))
    · intro z hz z' hz' hev heh
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      obtain ⟨hz',e'⟩ := mem_filter.mp hz'
      have he := e.trans e'.symm
      exact ext he (tr_ext hev (last_r (mem_filter.mp hz).2 (mem_filter.mp hz').2 he) heh)
  · calc
      _ = (384^3*128:ℝ) * U^4 * R^3 * H^4 := by ring
      _ ≤ _ := by gcongr; norm_num
