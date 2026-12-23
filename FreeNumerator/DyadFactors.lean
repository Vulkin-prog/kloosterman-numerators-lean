module

public import FreeNumerator.PrimeIdentity

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


theorem dyad_lower (h : M ∈ dyads Y) : 1/2 ≤ M := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)

theorem dyad_step (h : M ∈ dyads Y) : M = 1/2 ∨ 1 ≤ M := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  cases i with
  | zero => simp
  | succ i =>
    right
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]

theorem dyad_gap (h : M ∈ dyads Y) (h' : N ∈ dyads Y) (hlt : M < N) : 2*M ≤ N := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h'
  have hu : i < j := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (by linarith)
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ j from hu)
  rw [pow_succ] at he; linarith

theorem dyad_eq (h : M ∈ dyads Y) (h' : N ∈ dyads Y)
    (hm : n ∈ box M) (hn : n ∈ box N) : M = N := by
  have a := (mem_box (by linarith [dyad_lower h])).mp hm
  have b := (mem_box (by linarith [dyad_lower h'])).mp hn
  rcases lt_trichotomy M N with hl|hl|hl
  · linarith [dyad_gap h h' hl]
  · exact hl
  · linarith [dyad_gap h' h hl]

def slice (M : ℝ) (f : Fn) : Fn :=
  ⟨fun n => if n ∈ box M then f n else 0, by simp⟩

lemma slice_apply (M : ℝ) (f : Fn) (n : ℕ) :
    slice M f n = if n ∈ box M then f n else 0 := rfl

theorem split (f : Fn) (hn : (n:ℝ) ≤ Y) : (∑ M ∈ dyads Y, slice M f) n = f n := by
  by_cases hp : n = 0
  · subst n; simp
  obtain ⟨M,hm,h⟩ := cover_mem (Nat.pos_of_ne_zero hp) le_rfl hn
  have hi := (mem_filter.mp hm).1
  rw [_root_.sum_apply,sum_eq_single_of_mem M hi, slice_apply,ite_eq_left h]
  intro N hN hne
  rw [slice_apply,ite_eq_right (fun hh => hne (dyad_eq hN hi hh h))]

theorem conv_eq {a b c d : Fn} (h : ∀ n : ℕ, (n:ℝ) ≤ Y → a n = b n)
    (h' : ∀ n : ℕ, (n:ℝ) ≤ Y → c n = d n) (hn : (n:ℝ) ≤ Y) :
    (a*c) n = (b*d) n := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  rw [h _ ((Nat.cast_le.mpr (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp))).trans hn),
    h' _ ((Nat.cast_le.mpr (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp))).trans hn)]

variable {ι : Type*}

theorem split_product (s : Finset ι) (f : ι → Fn) (hn : (n:ℝ) ≤ Y) :
    (∏ i ∈ s, ∑ M ∈ dyads Y, slice M (f i)) n = (∏ i ∈ s, f i) n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact conv_eq (fun _ h => split _ h) (fun _ h => ih h) hn

def grids (ι : Type*) [Fintype ι] (Y : ℝ) : Finset (ι → ℝ) :=
  Fintype.piFinset (fun _ => dyads Y)

theorem split_all [Fintype ι] (f : ι → Fn) (hn : (n:ℝ) ≤ Y) :
    (∏ i, f i) n =
      ∑ w ∈ grids ι Y, (∏ i, slice (w i) (f i)) n := by
  rw [← split_product univ f hn]
  rw [prod_univ_sum (fun _ => dyads Y) (fun i r => slice r (f i)),_root_.sum_apply]
  rfl

