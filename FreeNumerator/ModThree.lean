module

public import FreeNumerator.BoxPeriod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Examples
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}



open Weights

def residueOne (x : ZMod 3) : ℂ := if x = 1 then 1 else 0
def bias (x : ZMod 3) : ℂ :=
  ch 3 x * (residueOne x - if x = 0 then 0 else (2:ℂ)⁻¹)

theorem one_norm (x : ZMod 3) : ‖residueOne x‖ ≤ 1 := by
  unfold residueOne; split <;> simp

theorem bias_norm (x : ZMod 3) : ‖bias x‖ ≤ 1 := by
  by_cases h : x = 0
  · subst x; norm_num [bias,residueOne]
  by_cases he : x = 1
  · rw [bias,residueOne,ite_eq_left he,ite_eq_right h,
      show (1:ℂ)-2⁻¹=2⁻¹ by norm_num,norm_mul,ch_norm]
    norm_num
  rw [bias,residueOne,ite_eq_right he,ite_eq_right h,zero_sub,norm_mul,ch_norm]
  norm_num

theorem bias_signal :
    ∑ x, bias x = Complex.I * (√(3:ℝ):ℂ) / 2 := by
  have hh : ∑ x, bias x = (ch 3 1 - ch 3 2)/2 := by
    rw [← one_run 0 bias]
    norm_num [sum_range_succ,bias,residueOne,show (2:ZMod 3) ≠ 0 from by decide,
      show (2:ZMod 3) ≠ 1 from by decide]
    ring
  have he : (2:ZMod 3) = -1 := by decide
  have hr : ch 3 1 = phase (1/3) := by
    simpa [ray] using (ray_ch (by decide : 0 < 3) 1 1).symm
  rw [hh,he,ch_neg,Complex.sub_conj,hr,phase_ofReal,Complex.exp_ofReal_mul_I_im,
    show (1/3:ℝ)*(2*π) = π-π/3 by ring,sin_pi_sub,sin_pi_div_three]
  push_cast; ring

theorem bias_point (hn : (n:ZMod 3) = 1) (m : ℕ) :
    phase ((m:ℝ)*(1/3))*delta 3 1 (m*n) = bias m := by
  have he : ((m*n:ℕ):ZMod 3) = (m:ZMod 3) := by rw [Nat.cast_mul,hn,mul_one]
  have hc : (m*n).Coprime 3 ↔ (m:ZMod 3) ≠ 0 := by
    rw [← isUnit_iff_coprime,he,isUnit_iff_ne_zero]
  have hr : phase ((m:ℝ)*(1/3)) = ch 3 m := by
    simpa [ray] using (ray_ch (by decide : 0 < 3) 1 m)
  simp only [delta,he,hc,show Nat.totient 3 = 2 by decide,Nat.cast_ofNat,Nat.cast_one,
    bias,residueOne,hr,ne_eq,ite_not]

theorem bias_factor (M N : ℝ) :
    rectangle (fun n => residueOne n) (box N) (box M)
      (fun m n => phase ((m:ℝ)*(1/3))*delta 3 1 (m*n)) =
        (∑ n ∈ box N, residueOne n) * ∑ m ∈ box M, bias m := by
  rw [rectangle,sum_mul]
  apply sum_congr rfl
  intro n _
  by_cases hn : (n:ZMod 3) = 1
  · simp_rw [bias_point hn]
  · simp [residueOne,hn]


/-- The nonzero main term in the example preceding (1.2), with
an explicit uniform error for real dyads. -/
theorem at_three (hm : 0 ≤ M) (hn : 0 ≤ N) :
    ‖rectangle (fun n => if (n:ZMod 3) = 1 then 1 else 0) (box N) (box M)
      (fun m n => phase ((m:ℝ)*(1/3))*delta 3 1 (m*n)) -
      Complex.I * (√(3:ℝ):ℂ) * (M*N) / 18‖ ≤ 12*M + 2*N := by
  let T := ∑ n ∈ box N, residueOne n
  let V := ∑ m ∈ box M, bias m
  have ht : ‖T - (N:ℂ)/3‖ ≤ 6 := by
    have hh := real_period hn residueOne one_norm
    have hs : ∑ x, residueOne x = 1 := by simp [residueOne]
    rw [hs,mul_one] at hh
    norm_num at hh
    exact hh
  have hv : ‖V - M/3 * (Complex.I * (√(3:ℝ):ℂ) / 2)‖ ≤ 6 := by
    have hh := real_period hm bias bias_norm
    rw [bias_signal] at hh
    norm_num at hh
    exact hh
  have hV : ‖V‖ ≤ 2*M :=
    (norm_sum_le ..).trans ((sum_pos_bound (fun _ _ => bias_norm _)).trans
      ((mul_one _).le.trans (card_box hm)))
  have ht' : ‖(N:ℂ)/3‖ = N/3 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,Complex.norm_ofNat]
  have h1 := mul_le_mul ht hV (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hv (norm_nonneg ((N:ℂ)/3))
  rw [← norm_mul] at h1 h2
  rw [ht'] at h2
  refine le_trans ?_ ((norm_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring)))
  apply le_of_eq
  congr 1
  rw [show (fun n : ℕ => if (n:ZMod 3) = 1 then (1:ℂ) else 0) =
    (fun n : ℕ => residueOne n) by rfl,bias_factor]
  dsimp only [T,V]
  ring
