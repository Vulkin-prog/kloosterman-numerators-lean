module

public import FreeNumerator.Costs

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Numerators Real 
namespace Batch
variable {S : Finset Tr} {s : Finset ℕ} {rows : Rows} {X A B W U H R L : ℝ}
  {a : ℕ} {z : List4} {T : Finset List4} (h : Batch S s rows X A B W U H R)


theorem split_mass (p : List4 → Prop) [DecidablePred p] {x y : ℝ}
    (hp : mass s rows B (T.filter p) ≤ x)
    (hn : mass s rows B (T.filter fun z => ¬p z) ≤ y) :
    mass s rows B T ≤ x + y := by
  refine le_trans (le_of_eq ?_) (add_le_add hp hn)
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sum_filter_add_sum_filter_not ..).symm

lemma cover (f : List4 → ℝ) (hf : ∀ i, 0 ≤ f i) (T E : Finset List4) :
    ∑ i ∈ T, f i ≤ (∑ i ∈ others T F G E, f i) +
      (∑ j ∈ E, ∑ i ∈ T with det F G j i = 0, f i) := by
  unfold others
  simp only [sum_filter]
  rw [sum_comm (s := E),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hnn : ∀ j ∈ E, 0 ≤ if det F G j i = 0 then f i else 0 :=
    fun j _ => by split <;> first | exact hf i | exact le_rfl
  split
  · exact le_add_of_nonneg_right (sum_nonneg hnn)
  · rename_i hn
    push Not at hn
    obtain ⟨j,hj,he⟩ := hn
    simpa only [zero_add,ite_eq_left he] using single_le_sum hnn hj

include h
lemma card_mod : (s.card : ℝ) ≤ 2*A :=
  (Nat.cast_le.mpr <| card_le_card h.sub).trans (card_box h.apos.le)

lemma flat_cost (hL : Scale (X^8) L) (ht : T ⊆ lists S)
    (he : ∀ z ∈ T, F z = 0 ∧ G z = 0) : mass s rows B T ≤ thin L A B U H := by
  have ha := h.apos; have hb := h.bpos; have hl := hL.pos
  refine (sum_pos_bound fun a ha => h.flat hL ha ht he).trans ?_
  exact mul_le_mul h.card_mod (le_mul_of_one_le_left (by positivity) hL.one)
    (by positivity) (by positivity)

lemma variable_cost (hL : Scale (X^8) L) (ht : T ⊆ lists S)
    (he : ∀ z ∈ T, F z ≠ 0 ∧ ¬exceptional z) :
    mass s rows B T ≤ broad L A B W U H R + thin L A B U H := by
  let k := fun a => (rows a).k
  choose E e using fun a => select T F G (k a) a
  have hA := h.apos; have hB := h.bpos; have hl := hL.pos
  have hf := h.front_nn L
  have htau : ∀ a ∈ s, (a.divisors.card : ℝ) ≤ L :=
    fun a ha => hL.divisors ((h.aa ha).trans h.xe)
  have hc := determinant T F G k E (fun a ha => ⟨pos_box (h.sub ha),le_box hA.le (h.sub ha)⟩)
    (by positivity) hl.le (fun a _ => e a) htau
    (fun _ hi _ hj => h.dtau hL (ht hi) (ht hj))
  refine le_trans (sum_le_sum (s := s) fun a _ => cover
    (fun z => ‖(rows a).bsum B z‖) (fun _ => norm_nonneg _) T (E a)) ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · have hn := (Nat.cast_le.mpr <| card_le_card ht).trans h.win.lists_card
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.trans
      (mul_le_mul_of_nonneg_left hn (by positivity))) hf)
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    unfold cost
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    rw [mul_comm (F z)]
    exact h.single hL ha (ht (mem_filter.mp hz).1)
  · refine le_trans (sum_pos_bound ?_) (mul_le_mul_of_nonneg_right h.card_mod
      (by positivity : 0 ≤ L * (2*B * (L^14*U^2*H^2))))
    intro a ha
    have hc' : ((E a).card : ℝ) ≤ L :=
      (Nat.cast_le.mpr (e a).2.1).trans (htau _ ha)
    refine le_trans (sum_pos_bound ?_) (mul_le_mul_of_nonneg_right hc' (by positivity))
    intro j hj
    have hj' := (e a).1 hj
    exact h.chosen hL ha ((filter_subset ..).trans ht)
      (fun z hz => (he z (mem_filter.mp hz).1).2) (ht hj') (he _ hj').1
      (fun z hz => (mem_filter.mp hz).2)

theorem allocate (hL : Scale (X^8) L) :
    mass s rows B (lists S) ≤ 2 * thin L A B U H + 3 * broad L A B W U H R := by
  rw [show ∀ x y : ℝ, 2*x+3*y = (x+y)+(y+(y+x)) by intros; ring]
  refine split_mass (fun z => F z = 0) (split_mass (fun z => G z = 0) ?_ ?_)
    (split_mass exceptional ?_ ?_)
  · exact h.flat_cost hL ((filter_subset ..).trans (filter_subset ..)) fun z hz =>
      ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  · exact h.constant_cost hL ((filter_subset ..).trans (filter_subset ..)) fun z hz =>
      ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  · exact h.exceptional_cost hL ((filter_subset ..).trans (filter_subset ..)) fun z hz =>
      ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  · exact h.variable_cost hL ((filter_subset ..).trans (filter_subset ..)) fun z hz =>
      ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩

