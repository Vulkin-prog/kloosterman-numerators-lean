module

public import FreeNumerator.UnitRate
public import FreeNumerator.DualBlock

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real

variable {Q N X L : ℝ} {β : ℕ → ℂ} {I : ℕ → Finset ℕ} {c : ℕ → ℕ}

theorem Ksum_len (β : ℕ → ℂ) (q : ℕ) (b : ℤ) (I : Finset ℕ) :
    ‖Ksum β q b I‖ ≤ ∑ n ∈ I, ‖β n‖ := by
  refine (norm_sum_le ..).trans <| sum_le_sum fun n _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (recPhase_norm ..)

theorem Ksum_crude (β : ℕ → ℂ) (q : ℕ) (b : ℤ) {I : Finset ℕ} (hi : I ⊆ box N)
    (hn : 0 ≤ N) : ‖Ksum β q b I‖ ≤ √(2*N) * l2 (box N) β := by
  have hh := l2_nn (box N) β
  exact (Ksum_len ..).trans ((sum_le_sum_of_subset_of_nonneg hi
    (by intros; positivity)).trans ((l2_l1 _ _).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (card_box hn)) hh)))

def singletonBlock (c : ℕ → ℕ) : Block :=
  ⟨c,fun _ => 1,fun _ j => if j = 0 then 1 else 0⟩

lemma singleton_valid (hc : ∀ q ∈ box Q, (c q).Coprime q) :
    (singletonBlock c).Valid Q 1 := by
  refine ⟨hc,fun q _ j _ => ?_,fun q _ j _ hv => ?_⟩
  · simp only [singletonBlock]; split <;> simp
  · by_cases hj : j = 0
    · simp [hj,singletonBlock,ng]
    · simp [hj,singletonBlock] at hv

def chosenK (β : ℕ → ℂ) (c : ℕ → ℕ) (I : ℕ → Finset ℕ) (q : ℕ) :=
  Ksum β q (c q) (I q)

lemma singleton_eq (c : ℕ → ℕ) (I : ℕ → Finset ℕ) (β : ℕ → ℂ) :
    rowSum (singletonBlock c) (fun q _ => I q) 1 β = chosenK β c I := by
  funext q
  simp [rowSum,singletonBlock,Block.num,freqs,ite_mul,chosenK]

lemma trivial_K (hq : 0 < Q) (hn : 0 < N) (β : ℕ → ℂ) (c : ℕ → ℕ)
    (hi : ∀ q ∈ box Q, Segment N (I q)) :
    l2 (box Q) (chosenK β c I) ≤ 2 * √(Q*N) * l2 (box N) β := by
  have hh := l2_nn (box N) β
  refine (l2_const _ _ (fun q hq => Ksum_crude β q (c q) (hi q hq).sub hn.le)).trans ?_
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (card_box hq.le)) (by positivity)).trans ?_
  rw [← mul_assoc,← sqrt_mul (by positivity),show 2*Q*(2*N) = 2^2*(Q*N) by ring,
    sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

/-- Bound (8.1), including the dyads containing the integer 1. -/
theorem unit_block (hL : Scale (X^80) L) (hx : 2 ≤ X)
    (hq : 0 < Q) (hn : 0 < N) (hqx : Q ≤ X) (hnx : N ≤ X)
    (hc : ∀ q ∈ box Q, (c q).Coprime q) (hi : ∀ q ∈ box Q, Segment N (I q))
    (β : ℕ → ℂ) :
    l2 (box Q) (chosenK β c I) ≤
      L^9 * √(Q*N) * l2 (box N) β * unitRate Q N := by
  have hh := l2_nn (box N) β; have hl := hL.pos; have hr := unitRate_pos hq hn
  by_cases ht : 1 ≤ Q ∧ 1 ≤ N ∧ Q/N ≤ Q^(1/16:ℝ)
  · obtain ⟨hQ,hN,he⟩ := ht
    have hu := single_one hq hn he
    have h := block_l2 hL hx hQ hN le_rfl hu (single_span hQ hn) (one_le_sqrt.mpr hQ)
      hqx hnx (single_upper hQ hN hqx hnx) (singleton_valid hc) β
      (I := fun q _ => I q) (fun q hq _ _ => hi q hq)
    rw [singleton_eq] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (rate_single hQ hN he) (by positivity)).trans ?_)
    have h4 : 4 ≤ L := (by norm_num : (4:ℝ) ≤ 2^20).trans hL.large
    calc
      _ ≤ L^8 * √(Q*N) * l2 (box N) β * 1 * (L * unitRate Q N) := by gcongr
      _ = _ := by ring
  · refine (trivial_K hq hn β c hi).trans ?_
    have ht' := trivial_unit hq hn ht
    have h2 : 2 ≤ L^9 := ((by norm_num : (2:ℝ) ≤ 2^20).trans hL.large).trans
      (le_self_pow₀ hL.one (by decide))
    exact (show 2 * √(Q*N) * l2 (box N) β ≤ L^9 * √(Q*N) * l2 (box N) β by gcongr).trans
      (le_mul_of_one_le_right (by positivity) ht')

