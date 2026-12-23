module

public import FreeNumerator.Counting

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

variable {C D w d a n : ℕ} {S : Finset ℕ}
theorem lcm_mod {x y : ℕ} (h : x ≡ y [MOD C]) (h' : x ≡ y [MOD D]) :
    x ≡ y [MOD C.lcm D] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
  exact Nat.lcm_dvd (Int.natCast_dvd.mp h.dvd) (Int.natCast_dvd.mp h'.dvd)

theorem lcm_cop (h : C.Coprime a) (h' : D.Coprime a) : (C.lcm D).Coprime a :=
  (h.mul_left h').of_dvd_left (Nat.lcm_dvd_mul ..)

/-- An interval in a single residue class. -/
structure AP (S : Finset ℕ) (D : ℕ) : Prop where
  same : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD D]
  between : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → x ≡ z [MOD D] → z ∈ S

theorem AP.divisible (ha : AP S D) (n : ℕ) : AP (S.filter (n ∣ ·)) (D.lcm n) := by
  constructor
  · intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact lcm_mod (ha.same _ hx _ hy)
      ((Nat.modEq_zero_iff_dvd.mpr ex).trans (Nat.modEq_zero_iff_dvd.mpr ey).symm)
  · intro x hx y hy z h1 h2 he
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨ha.between _ hx _ (mem_filter.mp hy).1 _ h1 h2
      (he.of_dvd (Nat.dvd_lcm_left ..)),?_⟩
    exact Nat.modEq_zero_iff_dvd.mp ((he.of_dvd (Nat.dvd_lcm_right ..)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr ex))

theorem AP.sum {R : Type*} [AddCommMonoid R] (ha : AP S D) (hd : 0 < D)
    (f : ℕ → R) :
    ∃ x : ℕ, (∑ b ∈ S, f b) = ∑ i ∈ range S.card, f (x + i*D) := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [h]⟩
  let x := S.min' h
  let y := S.max' h
  have hx : x ∈ S := min'_mem S h
  have hy : y ∈ S := max'_mem S h
  let T := range ((y-x)/D + 1)
  let g (i : ℕ) := x+i*D
  have he : T.image g = S := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have hh := Nat.le_of_lt_succ (mem_range.mp hi)
      have hxy : x ≤ y := min'_le S _ hy
      have hh' := (Nat.mul_le_mul_right _ hh).trans (Nat.div_mul_le_self (y-x) D)
      apply ha.between x hx y hy
      · exact Nat.le_add_right .. 
      · unfold g; omega
      · unfold g; rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
        exact dvd_mul_left ..
    · intro hz
      have h1 : x ≤ z := min'_le S _ hz
      have h2 : z ≤ y := le_max' S _ hz
      have hv := (Nat.modEq_iff_dvd' h1).mp (ha.same x hx z hz)
      exact mem_image.mpr ⟨(z-x)/D,mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
        (Nat.sub_le_sub_right h2 _))),by unfold g; rw [Nat.div_mul_cancel hv,Nat.add_sub_of_le h1]⟩
  have hg : Set.InjOn g ↑T := fun i _ j _ eq =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)
  have hc : S.card = (y-x)/D + 1 :=
    (congrArg card he.symm).trans ((card_image_iff.mpr hg).trans (card_range _))
  refine ⟨x,?_⟩
  rw [hc,← he,sum_image hg]

/-- Passing from a single class modulo C to classes modulo Cw. -/
theorem lift_card (hc : 0 < C) (hw : 0 < w)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD C]) :
    (S.image (fun x => x % (C*w))).card ≤ w := by
  let T := S.image (fun x => x % (C*w))
  have hs : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD C] := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    change u % (C*w) % C = v % (C*w) % C
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]
    exact h u hu v hv
  change T.card ≤ w
  conv_rhs => rw [← card_range w]
  apply card_le_card_of_injOn (fun x => x / C)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hc,mul_comm w C]
    exact Nat.mod_lt _ (Nat.mul_pos hc hw)
  · intro x hx y hy e
    have hh : x % C = y % C := hs _ hx _ hy
    rw [← Nat.mod_add_div x C,← Nat.mod_add_div y C,hh,show x/C = y/C from e]
