module

public import FreeNumerator.PeriodError

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


open Weights

/-- No monotonicity of the moving endpoint is needed on the long side. -/
theorem direct (hq : 0 < q) (hc : c.Coprime q) (hi : Segment N I) (hj : Segment M J)
    (hn : 0 ≤ N) (hb : l2 (box N) β ≤ √N) (h : ℕ → ℝ) :
    ‖domain β I J h (fun m n => delta q c (m*n))‖ ≤ 2*N := by
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (mass_l1 hn hi.sub hb))
  exact fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (period_error hq hc (hj.front _) n)

theorem direct_product (hq : 0 < q) (hn : 0 ≤ N) (hb : l2 (box N) β ≤ √N) (M : ℝ) :
    balancedProductMax M N β q ≤ 2*N := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨⟨w,y⟩,⟨hw,_⟩,rfl⟩
  dsimp only at hw ⊢
  rw [← domain_product hw.first]
  exact direct hq hw.cop hw.first hw.second hn hb _

theorem direct_plain (hq : 0 < q) (hm : 0 ≤ M) (hn : 0 ≤ N) (hb : l2 (box N) β ≤ √N) :
    balancedMax M N β q ≤ 2*N := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨w,hw,rfl⟩
  dsimp only
  rw [← domain_rectangle hm hw.second]
  exact direct hq hw.cop hw.first hw.second hn hb _

theorem direct_cumulative {f : ℕ → ℝ} (hn : 0 ≤ N) (hq : 0 ≤ Q₀)
    (h : ∀ q, 0 < q → 0 ≤ f q ∧ f q ≤ 2*N) :
    cumulative Q₀ f ≤ 6*Q₀*N := by
  rw [cumulative,show 6*Q₀*N = Q₀*(2*N) + 4*Q₀*N by ring]
  refine add_le_add ((sum_pos_bound (fun q hq => (h q (upto_pos hq)).2)).trans
    (mul_le_mul_of_nonneg_right (upto_card hq) (by positivity))) (Real.sSup_le ?_ (by positivity))
  rintro _ ⟨Q,hQ,rfl⟩
  have hp := zero_le_one.trans hQ.1
  refine (sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have he : ∑ q ∈ box Q, f q^2 ≤ 2*Q*(2*N)^2 :=
    (sum_pos_bound fun q hq => pow_le_pow_left₀ (h _ (pos_box hq)).1
      (h _ (pos_box hq)).2 2).trans (mul_le_mul_of_nonneg_right (card_box hp) (sq_nonneg _))
  calc
    _ ≤ Q*(2*Q*(2*N)^2) := mul_le_mul_of_nonneg_left he hp
    _ ≤ (4*Q*N)^2 := by nlinarith [sq_nonneg (Q*N)]
    _ ≤ _ := by gcongr; exact hQ.2

theorem long_level (hx : 1 < M*N) (hm : 0 < M) (hu : 16/31 ≤ mu0 M N)
    (hq : Q₀ ≤ (M*N)^(endpoint (mu0 M N)-ε)) : Q₀*(M*N)^ε ≤ M := by
  have hp := zero_lt_one.trans hx
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (M*N)^ε)).trans ?_
  rw [← rpow_add hp,sub_add_cancel]
  have hi : endpoint (mu0 M N) ≤ mu0 M N := by unfold endpoint; linarith
  refine (rpow_le_rpow_of_exponent_le hx.le hi).trans_eq ?_
  rw [mu0,Real.rpow_def_of_pos hp,mul_div_cancel₀ _ (log_pos hx).ne',exp_log hm]

theorem long_cost (hx : 1 < M*N) (hn : 0 ≤ N) (hq : 0 ≤ Q₀)
    (hd : δ ≤ ε) (h : Q₀*(M*N)^ε ≤ M) :
    6*Q₀*N ≤ 6*(M*N)^(1-δ) := by
  have hp := zero_lt_one.trans hx
  rw [mul_assoc,rpow_sub hp,rpow_one]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) (by norm_num)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hx.le hd) hq).trans h) hn
