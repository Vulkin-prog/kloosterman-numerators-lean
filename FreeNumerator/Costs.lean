module

public import FreeNumerator.Active

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Numerators Real 
namespace Batch
variable {S : Finset Tr} {s : Finset ℕ} {rows : Rows} {X A B W U H R L : ℝ}
  {a : ℕ} {z : List4} {T : Finset List4} (h : Batch S s rows X A B W U H R)
include h

def front (L A B W : ℝ) := L^6 * (W + B/A) * √A
def broad (L A B W U H R : ℝ) := front L A B W * (2*A*L * (2^34 * U^4 * R^3 * H^4))
def thin (L A B U H : ℝ) := 2*A * (L * (2*B * (L^14*U^2*H^2)))
def mass (s : Finset ℕ) (rows : Rows) (B : ℝ) (T : Finset List4) :=
  ∑ a ∈ s, ∑ z ∈ T, ‖(rows a).bsum B z‖

lemma front_nn (L : ℝ) : 0 ≤ front L A B W := by
  have := h.apos; have := h.wpos; have := h.bpos
  unfold front; positivity

theorem single (hL : Scale (X^8) L) (ha : a ∈ s) (hz : z ∈ lists S) :
    ‖(rows a).bsum B z‖ ≤ front L A B W * √(ng a (J (rows a).k z)) := by
  refine (Row.completed_row hL h.apos (h.sub ha) h.bpos (h.amax.trans h.xe)
    (h.valid _ ha) (mem_filter.mp hz).1 ((h.vi ha hz).trans (le_self_pow₀ hL.xone
      (by decide)))).trans ?_
  unfold front
  have := h.w _ ha
  gcongr

lemma mul_ng (ha : a ∈ s) (hz : z ∈ lists S) (hx : exceptional z)
    (hv : ∀ t ∈ parts z, (rows a).allow t) :
    √(ng a (J (rows a).k z)) ≤ H * √(ng a (F z)) := by
  obtain ⟨t,ht,he⟩ := hx
  have hs := (h.valid _ ha).support t (mem_all.mp (mem_filter.mp hz).1 t ht) (hv t ht)
  let k := (rows a).k
  have ge : (ng a (J k z) : ℝ) ≤ (ng a (k+t.h) : ℝ)*ng a (F z) := by
    have hg := exceptional_root (a : ℤ) k (t.h:ℤ) (F z) (G z)
      (by exact_mod_cast (pos_box (h.sub ha)).ne') he _ le_rfl
    simp only [Int.gcd,Int.natAbs_natCast] at hg
    unfold ng J
    exact_mod_cast hg
  have := h.win.hpos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact ge.trans (mul_le_mul_of_nonneg_right
    (hs.trans (le_self_pow₀ h.win.range.1 (by decide))) (by positivity))

theorem average (hL : Scale (X^8) L) (ht : T ⊆ lists S)
    (y : List4 → ℤ) (hy : ∀ z ∈ T, y z ≠ 0 ∧ |(y z : ℝ)| ≤ X^8)
    {D : ℝ} (hd : 0 ≤ D)
    (hg : ∀ z ∈ T, ∀ a ∈ s, (∀ t ∈ parts z, (rows a).allow t) →
      √(ng a (J (rows a).k z)) ≤ D * √(ng a (y z))) :
    mass s rows B T ≤ front L A B W * (2*A*L * (T.card * D)) := by
  have hf := h.front_nn L
  unfold mass
  rw [sum_comm]
  refine le_trans (sum_pos_bound (X := front L A B W * (D * (L * (2*A)))) ?_)
    (by apply le_of_eq; ring)
  intro z hz
  have hav := avg_gcd h.apos.le (hy z hz).1 (hL.tau_low (hy z hz).2)
  calc
    _ ≤ ∑ a ∈ s, front L A B W * (D * √(ng a (y z))) := by
      refine sum_le_sum fun a ha => ?_
      by_cases hv : ∀ t ∈ parts z, (rows a).allow t
      · exact (h.single hL ha (ht hz)).trans
          (mul_le_mul_of_nonneg_left (hg _ hz _ ha hv) hf)
      · simp only [Row.bsum,Row.test_off hv,sum_const_zero,norm_zero]; positivity
    _ = front L A B W * (D * ∑ a ∈ s, √(ng a (y z))) := by rw [mul_sum,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg h.sub (fun _ _ _ => by positivity)).trans hav) hd) hf

theorem constant_cost (hL : Scale (X^8) L) (ht : T ⊆ lists S)
    (he : ∀ z ∈ T, F z = 0 ∧ G z ≠ 0) : mass s rows B T ≤ broad L A B W U H R := by
  have ha := h.apos
  have hl := hL.pos
  have hf := h.front_nn L
  refine (h.average hL ht G (fun z hz => ⟨(he z hz).2,h.g (ht hz)⟩)
    (D := 1) zero_le_one (by intro z hz a _ _; simp [J,(he z hz).1])).trans ?_
  unfold broad
  rw [mul_one]
  have := (Nat.cast_le.mpr <| card_le_card ht).trans h.win.lists_card
  gcongr

theorem exceptional_cost (hL : Scale (X^8) L) (ht : T ⊆ lists S)
    (he : ∀ z ∈ T, F z ≠ 0 ∧ exceptional z) : mass s rows B T ≤ broad L A B W U H R := by
  have ha := h.apos
  have hl := hL.pos
  have hf := h.front_nn L
  have hh := h.win.hpos
  refine (h.average hL ht F (fun z hz => ⟨(he z hz).1,h.f (ht hz)⟩) hh.le
    (fun z hz a ha => h.mul_ng ha (ht hz) (he z hz).2)).trans ?_
  have hc := h.win.exceptional_count ht fun z hz => (he z hz).2
  unfold broad
  rw [show H^4 = H^3 * H by ring,← mul_assoc (_ * R^3)]
  gcongr

