module

public import FreeNumerator.Correction

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


/-- A rectangle, with the common coefficient sequence on the n-variable. -/
def rectangle (β : ℕ → ℂ) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ J, f m n

def residual (M D ξ : ℝ) (q c m n : ℕ) :=
  phase (m*ξ)*(delta q c (m*n) - localCoeff M D ξ q c m n)

def highSet (D : ℝ) (q : ℕ) := (range q).filter fun k => D < (denom q k:ℝ)
def smallSet (M D ξ : ℝ) (q : ℕ) := (range q).filter fun k =>
  (denom q k:ℝ) ≤ D ∧ √D/M < circ (ξ-(k:ℝ)/q)

/-- The coefficient of H_q(D), without the two weights. -/
def upper (D : ℝ) (q c m n : ℕ) :=
  (q:ℂ)⁻¹ * ∑ k ∈ highSet D q, conj (ray q k m)*recPhase q ((c:ZMod q)*k) n

def pureUpper (D ξ : ℝ) (q c m n : ℕ) := phase (m*ξ)*upper D q c m n

theorem wave_expansion (q : ℕ) (ξ : ℝ) (J s : Finset ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ J, phase (m*ξ) * ((q:ℂ)⁻¹ * ∑ k ∈ s, conj (ray q k m) * f k) =
        ∑ k ∈ s, waveWeight q ξ J k * f k := by
  simp only [waveWeight,ray,mul_sub,phase_sub,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem high_expansion (β : ℕ → ℂ) (D ξ : ℝ) (q c : ℕ) (I J : Finset ℕ) :
    rectangle β I J (pureUpper D ξ q c) =
      ∑ k ∈ highSet D q, waveWeight q ξ J k * Ksum β q ((c:ℤ)*k) I := by
  simp only [rectangle,pureUpper,upper,wave_expansion]
  simp only [Ksum,Int.cast_mul,Int.cast_natCast,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem split_freq (M D ξ : ℝ) (q : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range q, f k) - ∑ k ∈ localIndices M D ξ q, f k =
      (∑ k ∈ smallSet M D ξ q, f k) + ∑ k ∈ highSet D q, f k := by
  simp only [smallSet,localIndices,highSet,sum_filter,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases le_or_gt (denom q k:ℝ) D with h|h
  · rcases le_or_gt (circ (ξ-(k:ℝ)/q)) (√D/M) with h'|h'
    · simp [h,h',h.not_gt,h'.not_gt]
    · simp [h,h',h.not_gt,h'.not_ge]
  · simp [h,h.not_ge]

def smallError (M D ξ : ℝ) (q c : ℕ) (J : Finset ℕ) (n : ℕ) :=
  ∑ k ∈ smallSet M D ξ q, waveWeight q ξ J k * centered q c k n
def meanError (D ξ : ℝ) (q : ℕ) (J : Finset ℕ) (n : ℕ) :=
  ∑ k ∈ highSet D q, waveWeight q ξ J k * if n.Coprime q then average (denom q k) else 0

/-- The two errors in §9, before summation over n. -/
theorem expansion (hq : 0 < q) (hc : c.Coprime q) (M D ξ : ℝ) (J : Finset ℕ) (n : ℕ) :
    (∑ m ∈ J, residual M D ξ q c m n) - ∑ m ∈ J, pureUpper D ξ q c m n =
      smallError M D ξ q c J n - meanError D ξ q J n := by
  have he (m : ℕ) : delta q c (m*n) = (q:ℂ)⁻¹ *
      ∑ k ∈ range q, conj (ray q k m) * centered q c k n := by
    rw [← recode hq hc,inv_mul_cancel_left₀ (by positivity)]
  simp only [residual,mul_sub,sum_sub_distrib,he,localCoeff,pureUpper,upper,wave_expansion]
  rw [split_freq]
  simp only [smallError,meanError,centered,mul_sub,sum_sub_distrib]
  ring

theorem residual_zero (hq : 0 < q) (hm : 0 < M) (hD : 1 ≤ D) (hw : 2*D^2*√D < M)
    (c m n : ℕ) : residual M D 0 q c m n = delta q c (m*n) := by
  simp [residual,local_zero hq hm hD hw]
