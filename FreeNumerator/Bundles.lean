module

public import FreeNumerator.LinearRange
public import FreeNumerator.CompletedFibers
public import FreeNumerator.Lists

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace List4
open Lin

def parts (w : List4) : Finset Tr := {w.1.1,w.1.2,w.2.1,w.2.2}
def step (w : List4) : ℕ := (parts w).lcm (fun t => t.r.natAbs)

lemma all_parts {w : List4} {P : Tr → Prop} :
    (∀ t ∈ parts w, P t) ↔ (P w.1.1 ∧ P w.1.2) ∧ (P w.2.1 ∧ P w.2.2) := by
  simp [parts,and_assoc]

lemma mem_all {w : List4} {s : Finset Tr} : w ∈ quads s ↔ ∀ t ∈ parts w, t ∈ s := by
  rw [mem_quads,all_parts]

lemma meets {w : List4} {s : Finset Tr} {P : Tr → Prop} [DecidablePred P] :
    w ∈ quads (s.filter P) ↔ w ∈ quads s ∧ ∀ t ∈ parts w, P t := by
  simp only [mem_all,mem_filter,forall_and]

theorem V_cop {w : List4} {a : ℕ} : (V w).Coprime a ↔ ∀ t ∈ parts w, t.v.Coprime a := by
  rw [all_parts]
  simp only [V,Nat.coprime_mul_iff_left,and_assoc]

theorem V_cop' {w : List4} {a : ℕ} : a.Coprime (V w) ↔ ∀ t ∈ parts w, a.Coprime t.v := by
  rw [all_parts]
  simp only [V,Nat.coprime_mul_iff_right,and_assoc]

variable {w : List4} {a u v p d b x y : ℕ} {N B : ℝ}

lemma step_pos (hr : ∀ t ∈ parts w, t.r ≠ 0) : 0 < step w :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun t ht => Int.natAbs_ne_zero.mpr (hr t ht))

lemma dvd_step {t : Tr} (ht : t ∈ parts w) : t.r.natAbs ∣ step w :=
  dvd_lcm (f := fun t => t.r.natAbs) ht

lemma step_cop (hc : ∀ t ∈ parts w, t.r.natAbs.Coprime a) : (step w).Coprime a :=
  (Nat.Coprime.prod_left hc).of_dvd_left (Finset.lcm_dvd (s := parts w) (f := fun t => t.r.natAbs) fun _ h =>
    dvd_prod_of_mem (fun t : Tr => t.r.natAbs) h)

def domain (B N : ℝ) (v p d : ℕ) (w : List4) : Finset ℕ :=
  (box B).filter fun b => b.Coprime v ∧ ∀ t ∈ parts w, Fits N v p (d*t.v) t.r b

lemma in_domain :
    b ∈ domain B N v p d w ↔
      b ∈ box B ∧ b.Coprime v ∧ ∀ t ∈ parts w, Fits N v p (d*t.v) t.r b := mem_filter

lemma domain_class (hc : ∀ t ∈ parts w, t.r.natAbs.Coprime (d*t.v))
    (hx : x ∈ domain B N v p d w) (hy : y ∈ domain B N v p d w) :
    x ≡ y [MOD step w] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
  unfold step
  apply Finset.lcm_dvd
  intro t ht
  exact Int.natCast_dvd.mp (fixed_class (hc t ht) ((in_domain.mp hx).2.2 _ ht)
    ((in_domain.mp hy).2.2 _ ht)).dvd

lemma domain_between (hr : ∀ t ∈ parts w, t.r ≠ 0)
    (hx : x ∈ domain B N v p d w) (hy : y ∈ domain B N v p d w)
    (b : ℕ) (hxb : x ≤ b) (hby : b ≤ y) (hd : x ≡ b [MOD step w*v]) :
    b ∈ domain B N v p d w := by
  obtain ⟨hx,hxv,hxp⟩ := in_domain.mp hx
  obtain ⟨hy,hyv,hyp⟩ := in_domain.mp hy
  refine in_domain.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1.trans_le hxb,hby.trans
    (mem_Ioc.mp hy).2⟩,?_,?_⟩
  · exact (hd.of_dvd (dvd_mul_left ..)).gcd_eq.symm.trans hxv.gcd_eq_one
  · exact fun t ht => between (hr _ ht) (hxp _ ht) (hyp _ ht) hxb hby
      (hd.of_dvd (mul_dvd_mul (dvd_step ht) dvd_rfl))

theorem domain_slices (B N : ℝ) (v p d : ℕ) (w : List4)
    (hr : ∀ t ∈ parts w, t.r ≠ 0) (hc : ∀ t ∈ parts w, t.r.natAbs.Coprime (d*t.v))
    (f : ℕ → ℂ) (hf : ∀ b ∈ domain B N v p d w, ‖f b‖ ≤ 1)
    (he : ∀ x ∈ domain B N v p d w, ∀ y ∈ domain B N v p d w, x ≡ y [MOD v] →
      (∀ t ∈ parts w, sol p (d*t.v) t.r x ≡ sol p (d*t.v) t.r y [MOD v]) →
      f x = f y) :
    Slices (domain B N v p d w) (step w) v f := by
  refine ⟨fun _ hx _ hy => domain_class hc hx hy,
    fun _ hx _ hy => domain_between hr hx hy,?_,hf⟩
  intro x hx y hy hd
  exact he x hx y hy (hd.of_dvd (dvd_mul_left ..)) fun t ht =>
    local_congruence (hr _ ht) ((in_domain.mp hx).2.2 _ ht) ((in_domain.mp hy).2.2 _ ht)
      (hd.of_dvd (mul_dvd_mul (dvd_step ht) dvd_rfl))
