module

public import FreeNumerator.FourTerms
public import FreeNumerator.Coincidences

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Lin

/-- At fixed first modulus, the gamma coefficient and both shared phases
may be any bounded function of the triple and the class of n modulo w. -/
structure Row (a : ℕ) where
  N : ℝ
  w : ℕ
  p : ℕ
  d : ℕ
  u : ℕ
  k : ℤ
  c : ZMod a
  allow : Tr → Prop
  G : Tr → ℕ → ℂ

namespace Row
variable {a b : ℕ} {S : Finset Tr} {H : ℝ}

def n (r : Row a) (b : ℕ) (t : Tr) := sol r.p (r.d*t.v) t.r b

def ok (r : Row a) (b : ℕ) (t : Tr) : Prop :=
  r.allow t ∧ b.Coprime a ∧ b.Coprime r.w ∧ b.Coprime r.u ∧
  b.Coprime t.v ∧ Fits r.N r.w r.p (r.d*t.v) t.r b

def shared (r : Row a) (b : ℕ) (t : Tr) := r.G t (r.n b t)

def entry (r : Row a) (b : ℕ) (t : Tr) : ℂ :=
  if r.ok b t then r.shared b t * tone a r.k r.c b t else 0

def test (r : Row a) (z : List4) (b : ℕ) := fourth (r.entry b) z

structure Valid (r : Row a) (S : Finset Tr) (H : ℝ) : Prop where
  wpos : 0 < r.w
  upos : 0 < r.u
  aw : r.w.Coprime a
  au : r.u.Coprime a
  unit : IsUnit r.c
  mod : ∀ t ∈ S, r.allow t → ∀ i j : ℕ, i ≡ j [MOD r.w] → r.G t i = r.G t j
  norm : ∀ t ∈ S, r.allow t → ∀ n ∈ box r.N, ‖r.G t n‖ ≤ 1
  nonzero : ∀ t ∈ S, t.r ≠ 0
  prime : ∀ t ∈ S, t.v.Prime
  rv : ∀ t ∈ S, r.allow t → t.r.natAbs.Coprime (r.d*t.v)
  ra : ∀ t ∈ S, r.allow t → t.r.natAbs.Coprime a
  va : ∀ t ∈ S, r.allow t → t.v.Coprime a
  support : ∀ t ∈ S, r.allow t → (ng a (r.k+t.h) : ℝ) ≤ H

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
      ∑ b ∈ domain B r.N r.w r.p r.d z with b.Coprime (r.u * V z),
        fourth (r.shared b) z * recPhase a ((J r.k z : ZMod a) *
          (r.c * (V z : ZMod a)⁻¹)) b := by
  unfold bsum domain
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
