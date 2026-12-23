module

public import FreeNumerator.Margin

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
open FreeNumerator.Tree
variable {h : ℕ → ℝ} {hs : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}


theorem delta_norm (hq : 0 < q) (c n : ℕ) : ‖delta q c n‖ ≤ 2 := by
  have ht := Nat.totient_pos.mpr hq
  have hh : (q.totient:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ht)
  unfold delta
  refine (norm_sub_le ..).trans ?_
  split <;> split <;> simp only [norm_zero,norm_one,norm_inv,Complex.norm_natCast] <;> linarith

theorem residual_norm (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (ξ : ℝ) (c m n : ℕ) : ‖residual M D ξ q c m n‖ ≤ 4 := by
  rw [residual,norm_mul,phase_norm,one_mul]
  have h : 2/(q:ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hq)
  exact (norm_sub_le ..).trans (by linarith [delta_norm hq c (m*n),local_size hq hm hD hw ξ c m n])

theorem domain_crude (hi : Segment N I) (hj : Segment M J) (h : ℕ → ℝ)
    (hb : 0 ≤ B) (hg : ∀ m n, ‖g m n‖ ≤ B) (β : ℕ → ℂ) :
    ‖domain β I J h g‖ ≤ (∑ n ∈ box N, ‖β n‖)*((box M).card * B) := by
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hi.sub (fun n _ _ => norm_nonneg (β n))) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ((sum_pos_bound (fun m _ => hg m n)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <|
      card_le_card (hj.front (h n)).sub) hb))) (norm_nonneg _)

theorem at_moving (hq : 0 < q) (hm : 0 < M) (hd : 0 < cutoff (M*N))
    (hw : 2*(cutoff (M*N))^2*√(cutoff (M*N)) < M)
    (hz : w.Ok M N q) (hs : Steady h) (β : ℕ → ℂ) :
    ‖domain β w.I w.J h (residual M (cutoff (M*N)) w.ξ q w.c)‖ ≤ movingMax M N β q := by
  refine le_csSup ?_ ⟨(w,h),⟨hz,hs⟩,rfl⟩
  refine ⟨(∑ n ∈ box N, ‖β n‖)*((box M).card * (4:ℝ)),?_⟩
  rintro _ ⟨⟨u,t⟩,⟨hu,_⟩,rfl⟩
  exact domain_crude hu.first hu.second t (by norm_num) (residual_norm hq hm hd hw u.ξ u.c) β

theorem at_plain (hq : 0 < q) (hz : w.Ok M N q) (β : ℕ → ℂ) (hm : 0 < M) :
    ‖rectangle β w.I w.J (fun m n => delta q w.c (m*n))‖ ≤ balancedMax M N β q := by
  refine le_csSup ?_ ⟨w,hz,rfl⟩
  refine ⟨(∑ n ∈ box N, ‖β n‖)*((box M).card * (2:ℝ)),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  dsimp only
  rw [← domain_rectangle hm.le hu.second]
  exact domain_crude hu.first hu.second _ (by norm_num) (fun _ _ => delta_norm hq u.c _) β

theorem at_product (hq : 0 < q) (hz : w.Ok M N q) (β : ℕ → ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖product β w.I w.J y (fun m n => delta q w.c (m*n))‖ ≤ balancedProductMax M N β q := by
  refine le_csSup ?_ ⟨(w,y),⟨hz,hy⟩,rfl⟩
  refine ⟨(∑ n ∈ box N, ‖β n‖)*((box M).card * (2:ℝ)),?_⟩
  rintro _ ⟨⟨u,t⟩,⟨hu,_⟩,rfl⟩
  dsimp only at hu ⊢
  rw [← domain_product hu.first]
  exact domain_crude hu.first hu.second _ (by norm_num) (fun _ _ => delta_norm hq u.c _) β

@[simp] theorem moving_one (M N : ℝ) (β : ℕ → ℂ) : movingMax M N β 1 = 0 :=
  envelope_vanish fun _ _ => by simp [domain,residual_one]

@[simp] theorem twisted_one (M N : ℝ) (β : ℕ → ℂ) : twistedMax M N β 1 = 0 :=
  envelope_vanish fun _ _ => by simp [rectangle,residual_one]

namespace Room
variable (hr : Room M N Q R) (hx : 16 ≤ M*N)
include hr hx

theorem product_le (hq : 0 < q) (β : ℕ → ℂ) : productMax M N β q ≤ movingMax M N β q := by
  refine Real.sSup_le ?_ (envelope_nn ..)
  rintro _ ⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩
  dsimp only at hw ⊢
  rw [← domain_product hw.first]
  exact at_moving hq hr.mp (cutoff_pos hr.xp) (window_width hx hr.mmin) hw (steady_product hy) β

theorem balanced_le (hq : 0 < q) (β : ℕ → ℂ) : balancedMax M N β q ≤ movingMax M N β q := by
  refine Real.sSup_le ?_ (envelope_nn ..)
  rintro _ ⟨w,hw,rfl⟩
  have hb : ({w with ξ := 0} : Trial).Ok M N q := ⟨hw.cop,hw.first,hw.second⟩
  have he := at_moving hq hr.mp (cutoff_pos hr.xp) (window_width hx hr.mmin) hb
    (steady_constant (2*M)) β
  simpa only [domain,front,filter_true_of_mem (fun m hm => le_box hr.mp.le (hw.second.sub hm)),
    residual_zero hq hr.mp (cutoff_one hr.xone) (window_width hx hr.mmin),rectangle] using he

theorem balanced_product_le (hq : 0 < q) (β : ℕ → ℂ) :
    balancedProductMax M N β q ≤ movingMax M N β q := by
  refine Real.sSup_le ?_ (envelope_nn ..)
  rintro _ ⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩
  have hb : ({w with ξ := 0} : Trial).Ok M N q := ⟨hw.cop,hw.first,hw.second⟩
  have he := at_moving hq hr.mp (cutoff_pos hr.xp) (window_width hx hr.mmin) hb
    (steady_product hy) β
  dsimp only at hw ⊢
  rw [← domain_product hw.first]
  simpa only [domain,residual_zero hq hr.mp (cutoff_one hr.xone)
    (window_width hx hr.mmin)] using he
