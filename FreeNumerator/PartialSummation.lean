module

public import FreeNumerator.BoxBounds
public import FreeNumerator.Maxima

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


def tailBox (M : ℝ) (r : ℕ) := (box M).filter fun m => r < m

theorem tail_segment (M : ℝ) (r : ℕ) : Segment M (tailBox M r) := by
  refine ⟨filter_subset ..,?_⟩
  intro i hi j hj k hu hv
  exact mem_filter.mpr ⟨(Segment.all M).between i (mem_filter.mp hi).1 j
    (mem_filter.mp hj).1 k hu hv,(mem_filter.mp hi).2.trans_le hu⟩

def step (b : Bool) (r : ℕ) := free b (r+1) - free b r

theorem step_nn (b : Bool) (r : ℕ) : 0 ≤ step b r := by
  unfold step
  apply sub_nonneg.mpr
  rw [free_at (Nat.succ_pos r)]
  cases r with
  | zero =>
    simp only [ArithmeticFunction.map_zero,Nat.cast_one,log_one]
    split <;> norm_num
  | succ r =>
    rw [free_at (Nat.succ_pos r)]
    split
    · exact log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
    · exact le_rfl

theorem telescope (b : Bool) (n : ℕ) : ∑ r ∈ range n, step b r = free b n := by
  unfold step
  rw [sum_range_sub,ArithmeticFunction.map_zero,sub_zero]

theorem sum_by_steps (M : ℝ) (b : Bool) (W : ℕ → ℂ) :
    ∑ m ∈ box M, (free b m:ℂ)*W m =
      ∑ r ∈ range ⌊2*M⌋₊, (step b r:ℂ)*∑ m ∈ tailBox M r, W m := by
  simp only [tailBox,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := range ⌊2*M⌋₊)]
  apply sum_congr rfl
  intro m hm
  have he : (range ⌊2*M⌋₊).filter (fun r => r < m) = range m := by
    ext r
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hr => ⟨hr.trans_le (mem_Ioc.mp hm).2,hr⟩⟩
  rw [← sum_filter,he,← sum_mul,← Complex.ofReal_sum,telescope]

variable {B : ℝ}

/-- The two free weights are treated together. The logarithm is given
its exact variation, and the zero endpoint also handles the weight one. -/
theorem by_parts (hl : Scale X L) (hm : 0 ≤ M) (hx : 2*M ≤ X) (hb : 0 ≤ B)
    (b : Bool) (W : ℕ → ℂ) (h : ∀ r, ‖∑ m ∈ tailBox M r, W m‖ ≤ B) :
    ‖∑ m ∈ box M, (free b m:ℂ)*W m‖ ≤ L*B := by
  rw [sum_by_steps]
  have hw := (le_abs_self _).trans (free_bound hl ((Nat.floor_le (by positivity)).trans hx) b)
  rw [← telescope] at hw
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hb))
  rw [sum_mul]
  exact sum_le_sum fun r _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (step_nn ..)]
    exact mul_le_mul_of_nonneg_left (h _) (step_nn ..)
