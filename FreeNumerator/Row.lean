module

public import FreeNumerator.FourTerms
public import FreeNumerator.Coincidences

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Lin

namespace Row
variable {a b : ℕ} {S : Finset Tr} {H : ℝ}

def test (r : Row a) (z : List4) (b : ℕ) := fourth (r.entry b) z

variable {r : Row a} {z : List4} {t : Tr}

lemma entry_off (h : ¬r.ok b t) : r.entry b t = 0 := by simp [entry,h]

lemma test_eq (r : Row a) (z : List4) (b : ℕ) :
    r.test z b = if ∀ t ∈ parts z, r.ok b t then fourth (r.shared b) z *
      fourth (tone a r.k r.c b) z else 0 := by
  unfold test entry
  rw [fourth_ite, fourth_mul]
  simp only [all_parts]

lemma off (h : ¬∀ t ∈ parts z, r.ok b t) : r.test z b = 0 := by
  rw [test_eq,ite_eq_right h]

lemma valid_of_ok (h : ∀ t ∈ parts z, r.ok b t) :
    (∀ t ∈ parts z, r.allow t) ∧ b.Coprime a ∧ b.Coprime r.w ∧ b.Coprime (r.u * V z) ∧
    ∀ t ∈ parts z, Fits r.N r.w r.p (r.d*t.v) t.r b := by
  have hh := h z.1.1 (by simp [parts])
  rw [Nat.coprime_mul_iff_right,V_cop']
  exact ⟨fun t ht => (h _ ht).1,hh.2.1,hh.2.2.1,⟨hh.2.2.2.1,
    fun t ht => (h t ht).2.2.2.2.1⟩,fun t ht => (h _ ht).2.2.2.2.2⟩

lemma ok_of_valid (h : ∀ t ∈ parts z, r.allow t) (ha : b.Coprime a)
    (hw : b.Coprime r.w) (hu : b.Coprime (r.u * V z))
    (hf : ∀ t ∈ parts z, Fits r.N r.w r.p (r.d*t.v) t.r b) :
    ∀ t ∈ parts z, r.ok b t := by
  rw [Nat.coprime_mul_iff_right,V_cop'] at hu
  exact fun t ht => ⟨h t ht,ha,hw,hu.1,hu.2 _ ht,hf _ ht⟩

lemma test_off (ha : ¬∀ t ∈ parts z, r.allow t) (b : ℕ) : r.test z b = 0 :=
  off (fun h => ha (valid_of_ok h).1)

lemma test_bound (h : r.Valid S H) (hz : z ∈ quads S) (b : ℕ) : ‖r.test z b‖ ≤ 1 := by
  apply fourth_norm
  intro t ht
  unfold entry
  split
  · rename_i he
    rw [norm_mul,tone,ch_norm,mul_one]
    exact h.norm t (mem_all.mp hz t ht) he.1 _ he.2.2.2.2.2.range
  · simp

def bsum (r : Row a) (B : ℝ) (z : List4) := ∑ b ∈ box B, r.test z b

theorem collect (r : Row a) (z : List4) (B : ℝ)
    (hz : ∀ t ∈ parts z, r.allow t) (hv : (V z).Coprime a) :
    r.bsum B z =
      ∑ b ∈ List4.domain B r.N r.w r.p r.d z with b.Coprime (r.u * V z),
        fourth (r.shared b) z * recPhase a ((J r.k z : ZMod a) *
          (r.c * (V z : ZMod a)⁻¹)) b := by
  unfold bsum List4.domain
  rw [filter_filter,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [test_eq,four_tones hv,recPhase]
  by_cases ho : ∀ t ∈ parts z, r.ok b t
  · obtain ⟨_,h₁,h₂,h₃,h₄⟩ := valid_of_ok ho
    have h5 : (b.Coprime r.w ∧ ∀ t ∈ parts z, Fits r.N r.w r.p (r.d*t.v) t.r b) ∧
        b.Coprime (r.u * V z) := ⟨⟨h₂,h₄⟩,h₃⟩
    rw [ite_eq_left ho,ite_eq_left h5,ite_eq_left h₁]
  · rw [ite_eq_right ho]
    split
    · rename_i he
      have hh : ¬b.Coprime a := fun h => ho (ok_of_valid hz h he.1.1 he.2 he.1.2)
      rw [ite_eq_right hh,mul_zero]
    · rfl
