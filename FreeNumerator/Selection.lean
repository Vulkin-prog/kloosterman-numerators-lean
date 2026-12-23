module

public import FreeNumerator.Gcd

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Numerators
variable {ι : Type*} (S : Finset ι) (F G : ι → ℤ)

def hits (x : ℤ) (d : ℕ) := S.filter fun i => (d : ℤ) ∣ F i * x + G i

def others (E : Finset ι) :=
  S.filter fun j => ∀ i ∈ E, det F G i j ≠ 0

def bigRoot (T : Finset ι) (i : ι) : Prop :=
  i ∈ T ∧ ∀ j ∈ T, (T.filter fun k => det F G j k = 0).card ≤
    (T.filter fun k => det F G i k = 0).card

/-- At each divisor of the current modulus select a largest root class, whenever present. -/
def Selected (x : ℤ) (a : ℕ) (E : Finset ι) : Prop :=
  E ⊆ S ∧ E.card ≤ a.divisors.card ∧ ∀ d ∈ a.divisors,
  (hits S F G x d).Nonempty → ∃ k ∈ E, bigRoot F G (hits S F G x d) k

theorem select (x : ℤ) (a : ℕ) : ∃ E, Selected S F G x a E := by
  let D := a.divisors.filter fun d => (hits S F G x d).Nonempty
  have hex : ∀ d : D, ∃ i, bigRoot F G (hits S F G x d) i := by
    intro d
    let T := hits S F G x d
    obtain ⟨k,hk,hmax⟩ := T.exists_max_image (fun i => (T.filter fun j => det F G i j = 0).card)
      (mem_filter.mp d.property).2
    exact ⟨k,hk,hmax⟩
  choose i hi using hex
  refine ⟨D.attach.image i, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp (hi d).1).1
  · exact card_image_le.trans (by rw [card_attach]; exact card_filter_le ..)
  · intro d hd hp
    let u : D := ⟨d,mem_filter.mpr ⟨hd,hp⟩⟩
    exact ⟨i u,mem_image_of_mem i (mem_attach _ u),hi u⟩

def trials (d : ℕ) (i j : ι) : ℝ :=
  if det F G i j ≠ 0 ∧ (d : ℤ) ∣ det F G i j then 1 else 0

theorem trials_nn (d : ℕ) (i j : ι) : 0 ≤ trials F G d i j := by
  unfold trials; split <;> simp

theorem hit_sq {a d : ℕ} {x : ℤ} {E : Finset ι}
    (hE : Selected S F G x a E) (hd : d ∈ a.divisors) :
    ((hits (others S F G E) F G x d).card : ℝ)^2 ≤
      ∑ i ∈ S, ∑ j ∈ S, trials F G d i j := by
  let T := hits S F G x d
  let U := hits (others S F G E) F G x d
  have hU : U ⊆ T := fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hT : T ⊆ S := filter_subset ..
  have hn := trials_nn F G d
  by_cases h : T.Nonempty
  · obtain ⟨k,hk,_,hmax⟩ := hE.2.2 d hd h
    have hu : U.card ≤ (T.filter fun j => det F G k j ≠ 0).card :=
      card_le_card fun j hj => mem_filter.mpr
        ⟨hU hj,(mem_filter.mp (mem_filter.mp hj).1).2 k hk⟩
    calc
      _ ≤ (T.card : ℝ) * U.card := by
        rw [sq]; gcongr
      _ = ∑ _i ∈ T, (U.card : ℝ) := by simp
      _ ≤ ∑ i ∈ T, ∑ j ∈ S, trials F G d i j := by
        refine sum_le_sum fun i hi => ?_
        have h1 : (T.filter fun j => det F G i j = 0).card ≤
            (T.filter fun j => det F G k j = 0).card := hmax i hi
        have hpart (u : ι) : (T.filter fun j => det F G u j = 0).card +
            (T.filter fun j => det F G u j ≠ 0).card = T.card :=
          card_filter_add_card_filter_not (s := T) (fun j => det F G u j = 0)
        have h2 := hpart k
        have h3 := hpart i
        have hc : U.card ≤ (T.filter fun j => det F G i j ≠ 0).card := by
          omega
        simp only [trials, sum_boole]
        apply Nat.cast_le.mpr
        refine hc.trans (card_le_card ?_)
        intro j hj
        obtain ⟨hj,hnz⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hT hj,hnz,det_dvd F G (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT fun i _ _ => sum_nonneg fun j _ => hn i j
  · have hh : U = ∅ := not_nonempty_iff_eq_empty.mp (mt (Nonempty.mono hU) h)
    change (U.card : ℝ)^2 ≤ _
    rw [hh]; simp only [card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
