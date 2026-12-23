module

public import FreeNumerator.Bisection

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


def magnitude (β : ℕ → ℂ) (n : ℕ) : ℂ := ‖β n‖

@[simp] lemma mag_norm (β : ℕ → ℂ) (n : ℕ) : ‖magnitude β n‖ = ‖β n‖ := by simp [magnitude]
@[simp] lemma mag_l2 (I : Finset ℕ) (β : ℕ → ℂ) : l2 I (magnitude β) = l2 I β :=
  l2_congr fun _ _ => mag_norm ..

theorem l1_le (hn : 0 ≤ N) (hb : l2 (box N) β ≤ √N) :
    ∑ n ∈ box N, ‖β n‖ ≤ 2*N := by
  refine (l2_l1 _ _).trans ?_
  have h : √((box N).card:ℝ) ≤ 2*√N := (sqrt_le_iff).mpr ⟨by positivity,by
    rw [mul_pow,sq_sqrt hn]; linarith [card_box hn]⟩
  exact (mul_le_mul h hb (l2_nn ..) (by positivity)).trans_eq (by rw [mul_assoc,mul_self_sqrt hn])

theorem phi_inv (hL : Scale X L) (hp : 0 < Q) (hx : 2*Q ≤ X) (hq : q ∈ box Q) :
    (q.totient:ℝ)⁻¹ ≤ L/Q := by
  have hh := pos_box hq; have ht := Nat.totient_pos.mpr hh
  rw [le_div_iff₀ hp,mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right ((mem_box hp.le).mp hq).1.le (by positivity)).trans <|
    (phi_ratio hh).trans (hL.divisors ((le_box hp.le hq).trans hx))

theorem local_size (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (ξ : ℝ) (c m n : ℕ) : ‖localCoeff M D ξ q c m n‖ ≤ 2/(q:ℝ) := by
  by_cases h : ∃ d v, closeTo M D ξ d v ∧ d ∣ q
  · obtain ⟨d,v,h,hd⟩ := h
    rw [localCoeff,local_single hq hm hD hw h,ite_eq_left hd,sum_singleton,norm_mul,
      norm_inv,Complex.norm_natCast,norm_mul,Complex.norm_conj,ray,phase_norm,one_mul,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (center_two hq ..) (by positivity)
  rw [localCoeff,local_empty hq h,sum_empty,mul_zero,norm_zero]; positivity

theorem residual_majorant (hL : Scale X L) (hp : 0 < Q) (hx : 2*Q ≤ X)
    (hq : q ∈ box Q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (ξ : ℝ) (c m n : ℕ) :
    ‖residual M D ξ q c m n‖ ≤ (delta q c (m*n)).re + 4*(L/Q) := by
  have hh := pos_box hq
  have ht := Nat.totient_pos.mpr hh
  have ha := phi_inv hL hp hx hq
  have hb : 2/(q:ℝ) ≤ 2*(L/Q) := by
    rw [← mul_div_assoc]
    have hl := hL.pos
    gcongr
    · exact le_mul_of_one_le_right (by norm_num) hL.one
    · exact ((mem_box hp.le).mp hq).1.le
  rw [residual,norm_mul,phase_norm,one_mul]
  refine (norm_sub_le ..).trans ((add_le_add_right ((local_size hh hm hD hw ξ c m n).trans hb) _).trans ?_)
  have h1 : ‖delta q c (m*n)‖ ≤ (delta q c (m*n)).re + 2*(q.totient:ℝ)⁻¹ := by
    unfold delta
    refine (norm_sub_le ..).trans ?_
    have he : ((q.totient:ℂ)⁻¹).re = (q.totient:ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
    split <;> split <;> simp only [Complex.sub_re,Complex.one_re,Complex.zero_re,norm_one,norm_zero,
      norm_inv,Complex.norm_natCast,he] <;> linarith [show 0 ≤ (q.totient:ℝ)⁻¹ by positivity]
  linarith

theorem domain_majorant {B : ℝ} (hd : ∀ m n, ‖g m n‖ ≤ (delta q c (m*n)).re+B)
    (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ) :
    ‖domain β I J h g‖ ≤ ‖rectangle (magnitude β) I J (fun m n => delta q c (m*n))‖ +
      ((J.card:ℝ)*B)*∑ n ∈ I, ‖β n‖ := by
  have he (n : ℕ) : ‖∑ m ∈ front J (h n), g m n‖ ≤
      (∑ m ∈ J, delta q c (m*n)).re + (J.card:ℝ)*B := by
    rw [Complex.re_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine (norm_sum_le ..).trans <| le_trans (sum_le_sum (fun m _ => hd m n))
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_)
    exact fun m _ _ => (norm_nonneg _).trans (hd m n)
  refine le_trans (norm_sum_le ..) <| le_trans ?_
    (add_le_add_left (Complex.re_le_norm _) _)
  rw [rectangle,Complex.re_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul,magnitude,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm ((J.card:ℝ)*B),← mul_add]
  exact mul_le_mul_of_nonneg_left (he n) (norm_nonneg _)
