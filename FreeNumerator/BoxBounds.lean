module

public import FreeNumerator.PrimeBoxes
public import FreeNumerator.Norms
import Mathlib.Data.Nat.Choose.Bounds

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


lemma ones_at (hn : 0 < n) : ones n = 1 := by
  simp [ones,ArithmeticFunction.zeta_apply_ne hn.ne']

lemma free_at (hn : 0 < n) (b : Bool) :
    free b n = if b then Real.log n else 1 := by
  cases b
  · exact ones_at hn
  · exact ArithmeticFunction.log_apply

lemma sign_bound (hl : Scale X L) (k j : ℕ) : |sign k j| ≤ L^k := by
  rw [sign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  have h : ((k.choose (j+1)):ℝ) ≤ 2^k := by exact_mod_cast Nat.choose_le_two_pow k (j+1)
  exact h.trans (pow_le_pow_left₀ (by norm_num) ((by norm_num : (2:ℝ) ≤ 2^20).trans hl.large) _)

lemma free_bound (hl : Scale X L) (hn : (n:ℝ) ≤ X) (b : Bool) :
    |free b n| ≤ L := by
  by_cases hp : n = 0
  · subst n; simpa using hl.pos.le
  rw [free_at (Nat.pos_of_ne_zero hp)]
  split
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hp
    rw [abs_of_nonneg (Real.log_nonneg hh)]
    exact (log_le_log (zero_lt_one.trans_le hh) hn).trans hl.log
  · simpa using hl.one

lemma factor_bound (hl : Scale X L) (hn : (n:ℝ) ≤ X) (z : ℝ) (w : Pattern j)
    (s : Slot j) : |factor z w s n| ≤ L := by
  rw [factor,slice_apply]
  split
  · rw [weight]
    split
    · simp only [muSmall,ArithmeticFunction.coe_mk]
      split
      · exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n) :
          |(ArithmeticFunction.moebius n:ℝ)| ≤ 1) hl.one
      · simpa using hl.pos.le
    · exact free_bound hl hn _
  · simpa using hl.pos.le

variable {ι : Type*}

theorem product_bound (hl : Scale X L) (hn : (n:ℝ) ≤ X) (s : Finset ι) (f : ι → Fn)
    (h : ∀ i, ∀ n : ℕ, (n:ℝ) ≤ X → |f i n| ≤ L) :
    |(∏ i ∈ s, f i) n| ≤ L^(2*s.card) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty,card_empty,mul_zero,pow_zero,ArithmeticFunction.one_apply]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => f i a * (∏ j ∈ s, f j) b)]
    have hp := hl.pos
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ n.divisors, L * L^(2*s.card) := by
        apply sum_le_sum
        intro a ha
        rw [abs_mul]
        exact mul_le_mul (h i a ((Nat.cast_le.mpr (Nat.divisor_le ha)).trans hn))
          (ih ((Nat.cast_le.mpr (Nat.div_le_self n a)).trans hn)) (abs_nonneg _) hp.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (hl.divisors hn) (by positivity)).trans_eq ?_
        rw [Nat.mul_add,mul_one,pow_add]; ring

theorem rest_bound (hl : Scale X L) (hn : (n:ℝ) ≤ X) (hj : j < k)
    (z : ℝ) (w : Pattern j) (s : Slot j) :
    |rest z w s n| ≤ L^(4*k) := by
  refine (product_bound hl hn (univ.erase s) (factor z w)
    (fun i _ h => factor_bound hl h z w i)).trans (hl.pow ?_)
  rw [card_erase_of_mem (mem_univ s),card_univ,slot_count]
  omega

theorem coefficient_norm (hl : Scale X L) (hn : 0 ≤ N) (hx : 2*N ≤ X) (hj : j < k)
    (z : ℝ) (w : Pattern j) (s : Slot j) :
    l2 (box N) (fun n => (rest z w s n : ℂ)) ≤ L^(4*k+1)*√N := by
  have hp := hl.pos
  rw [pow_succ,mul_assoc]
  refine (show l2 (box N) (fun n => (rest z w s n : ℂ)) ≤ L^(4*k)*√((box N).card:ℝ)
    from ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [l2_sq,mul_pow,sq_sqrt (by positivity),mul_comm]
    refine le_trans (b := ∑ _ ∈ box N, (L^(4*k))^2) (sum_le_sum ?_) (by simp)
    intro n h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (rest_bound hl
      (((mem_box hn).mp h).2.trans hx) hj z w s) _
  · apply (sqrt_le_iff).mpr
    rw [mul_pow,sq_sqrt hn]
    exact ⟨by positivity, (card_box hn).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [hl.large]) hn)⟩
