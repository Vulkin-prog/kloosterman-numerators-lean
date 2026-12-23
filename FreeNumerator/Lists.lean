module

public import FreeNumerator.Energy
public import Mathlib.Algebra.Field.ZMod

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

/-- A summand retained in the fourth moment. -/
structure Tr where
  v : ℕ
  r : ℤ
  h : ℕ
  deriving DecidableEq

abbrev List4 := Quad Tr

namespace List4
variable {P D : ℤ} {s : Finset Tr} {w : List4}

def V (w : List4) : ℕ := w.1.1.v * w.1.2.v * w.2.1.v * w.2.2.v

def form (f : Tr → ℤ) (w : List4) : ℤ :=
  f w.1.1 * w.1.2.v * w.2.1.v * w.2.2.v +
  f w.1.2 * w.1.1.v * w.2.1.v * w.2.2.v -
  f w.2.1 * w.1.1.v * w.1.2.v * w.2.2.v -
  f w.2.2 * w.1.1.v * w.1.2.v * w.2.1.v

def F := form Tr.r
def G := form fun t => t.r * t.h

def val (P D : ℤ) (t : Tr) := t.r * (P + D * t.h)

def admiss (P D : ℤ) (t : Tr) : Prop := P + D * t.h ≠ 0

def atPrime (P D : ℤ) (t : Tr) : Vec :=
  fun p => if t.v = p ∧ ¬(p : ℤ) ∣ D then (val P D t : ZMod p) else 0

lemma form_eq (P D : ℤ) (w : List4) : form (val P D) w = P * F w + D * G w := by
  unfold F G form val; ring

lemma V_pos (hw : w ∈ quads s) (hv : ∀ t ∈ s, t.v.Prime) : 0 < V w := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := mem_quads.mp hw
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hv _ ha).pos (hv _ hb).pos) (hv _ hc).pos)
    (hv _ hd).pos

lemma outside (p v : ℕ) (hp : p.Prime) (hv : v.Prime) :
    ¬p ∣ (if v = p then 1 else v) := by
  split
  · exact hp.not_dvd_one
  · rw [Nat.prime_dvd_prime_iff_eq hp hv]
    exact Ne.symm ‹v ≠ p›

lemma one_term (P D : ℤ) (p l : ℕ) (hd : ¬(p : ℤ) ∣ D)
    (t : Tr) (h : (if t.v = p then 1 else t.v) ∣ l) :
    ∃ c : ℤ, (p : ℤ) * l * val P D t = t.v * c ∧
      (c : ZMod p) = (l : ZMod p) * atPrime P D t p := by
  by_cases he : t.v = p
  · exact ⟨l * val P D t, by rw [he]; ring, by simp [atPrime,he,hd]⟩
  rw [ite_eq_right he] at h
  obtain ⟨j,rfl⟩ := h
  exact ⟨p * (j : ℤ) * val P D t, by push_cast; ring, by simp [atPrime,he]⟩

set_option maxHeartbeats 600000 in
theorem orthogonal (hw : w ∈ quads s) (hv : ∀ t ∈ s, t.v.Prime)
    (he : P * F w + D * G w = 0) : Axis.bal (atPrime P D) w := by
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := mem_quads.mp hw
  funext p
  simp only [Pi.add_apply]
  by_cases h : p.Prime ∧ ¬(p : ℤ) ∣ D
  swap
  · have hh (t : Tr) (ht : t ∈ s) : atPrime P D t p = 0 := by
      unfold atPrime
      split
      · rename_i hs
        exact (h ⟨hs.1 ▸ hv t ht,hs.2⟩).elim
      · rfl
    rw [hh _ ha,hh _ hb,hh _ hc,hh _ hd]
  obtain ⟨hp,hdp⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let g (t : Tr) := if t.v = p then 1 else t.v
  let l := g w.1.1 * g w.1.2 * (g w.2.1 * g w.2.2)
  have hl : (l : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    simp only [l,hp.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨outside _ _ hp (hv _ ha),outside _ _ hp (hv _ hb)⟩,
      not_or.mpr ⟨outside _ _ hp (hv _ hc),outside _ _ hp (hv _ hd)⟩⟩
  obtain ⟨a,ea,fa⟩ := one_term P D p l hdp w.1.1
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨b,eb,fb⟩ := one_term P D p l hdp w.1.2
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨c,ec,fc⟩ := one_term P D p l hdp w.2.1
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  obtain ⟨d,ed,fd⟩ := one_term P D p l hdp w.2.2
    (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  have ee : a + b = c + d := by
    apply mul_left_cancel₀ (by exact_mod_cast (V_pos hw hv).ne' : (V w : ℤ) ≠ 0)
    rw [← form_eq] at he
    unfold V; push_cast
    unfold form at he
    linear_combination
      ((p:ℤ)*l)*he - ((w.1.2.v:ℤ)*w.2.1.v*w.2.2.v)*ea -
      ((w.1.1.v:ℤ)*w.2.1.v*w.2.2.v)*eb + ((w.1.1.v:ℤ)*w.1.2.v*w.2.2.v)*ec +
      ((w.1.1.v:ℤ)*w.1.2.v*w.2.1.v)*ed
  apply mul_left_cancel₀ hl
  rw [mul_add,mul_add,← fa,← fb,← fc,← fd,← Int.cast_add,← Int.cast_add,ee]
