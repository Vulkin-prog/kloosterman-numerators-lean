module

public import FreeNumerator.Fourth
public import PrimeVariance.Grid

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 PrimeVariance Grid

namespace Sample
variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {D R H U : ℝ} {b : ℕ}

def near (R u v : ℝ) := ∃ k : ℤ, R * |u-v-k| < 1

lemma self (R u : ℝ) : near R u u := ⟨0,by simp⟩

lemma swap {u v : ℝ} (h : near R u v) : near R v u := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,?_⟩
  rw [Int.cast_neg,show v-u- -(k:ℝ) = -(u-v-k) by ring,abs_neg]
  exact hk

def Crowd (s : Finset ι) (x : ι → ℝ) (R D : ℝ) :=
  ∀ i ∈ s, ((s.filter (fun j => near R (x i) (x j))).card : ℝ) ≤ D

theorem Crowd.sub {t : Finset ι} (h : Crowd s x R D) (ht : t ⊆ s) : Crowd t x R D :=
  fun i hi => (Nat.cast_le.mpr <| card_le_card <| filter_subset_filter _ ht).trans (h i (ht hi))

/-- Select a separated subfamily starting with a largest weight.
All copies of the same frequency are counted. -/
theorem greedy (h : Crowd s x R D) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∃ t ⊆ s, Separated t x R ∧ ∑ i ∈ s, y i ≤ D * ∑ i ∈ t, y i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅,by simp,by simp [Separated],by simp⟩
    obtain ⟨i,hi,hl⟩ := s.exists_max_image y hs
    let p (j : ι) := near R (x i) (x j)
    let w := s.filter (fun j => ¬p j)
    have hw : w ⊂ s := filter_ssubset.mpr ⟨i,hi,not_not.mpr (self R _)⟩
    obtain ⟨t,ht,he,hb⟩ := ih w hw (h.sub hw.1) (fun j hj => hy _ (hw.1 hj))
    have nt (j : ι) (hj : j ∈ t) : ¬near R (x i) (x j) := (mem_filter.mp (ht hj)).2
    have ni : i ∉ t := fun hi => nt i hi (self ..)
    refine ⟨insert i t,insert_subset hi (ht.trans hw.1),?_,?_⟩
    · intro a ha b hb' hn k
      rcases mem_insert.mp ha with ea|hha <;> rcases mem_insert.mp hb' with eb|hhb
      · exact (hn (ea.trans eb.symm)).elim
      · rw [ea]; exact le_of_not_gt fun h' => nt _ hhb ⟨k,h'⟩
      · rw [eb]; exact le_of_not_gt fun h' => nt _ hha (swap ⟨k,h'⟩)
      · exact he _ hha _ hhb hn k
    · rw [sum_insert ni,mul_add,← sum_filter_add_sum_filter_not s p]
      exact add_le_add ((sum_pos_bound (fun j hj => hl _ (mem_filter.mp hj).1)).trans
        (mul_le_mul_of_nonneg_right (h i hi) (hy i hi))) hb

theorem fourth {S : Finset Tr} (hw : Window S U H R) (hb : 0 < b)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (b:ℝ) * x i = k) (hD : 0 ≤ D) (hd : Crowd s x R D)
    (f : Tr → ℂ) :
    ∑ i ∈ s, ‖poly S f (x i)‖^4 ≤ 116*R*D*moment S f R := by
  have hr := hw.range.2.2
  obtain ⟨t,ht,hsep,hs⟩ := greedy hd (fun i => ‖poly S f (x i)‖^4) (by intros; positivity)
  have he (m : ℤ) (hm : m ∈ band (2*R)) :
      (-⌊2*R⌋₊:ℤ) ≤ m ∧ (m:ℝ) ≤ ((-⌊2*R⌋₊:ℤ):ℝ) + 4*R := by
    refine ⟨(mem_Icc.mp hm).1,?_⟩
    have h1 : (m:ℝ) ≤ ⌊2*R⌋₊ := by exact_mod_cast (mem_Icc.mp hm).2
    push_cast; linarith [Nat.floor_le (show 0 ≤ 2*R by linarith)]
  have hh := additive (by linarith : 0 ≤ R) (by linarith : 1 ≤ 4*R) hb
    (fun i hi => hx i (ht hi)) hsep _ _ he (fourier2 S f)
  simp_rw [← phase_agrees,← hw.square,norm_pow,← pow_mul] at hh
  exact hs.trans ((mul_le_mul_of_nonneg_left hh hD).trans (by unfold moment; apply le_of_eq; ring))
