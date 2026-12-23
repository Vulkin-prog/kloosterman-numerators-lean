module

public import FreeNumerator.RestorationRows
public import FreeNumerator.WeightCut

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}


theorem delta_window (hq : 0 < q) (hf : 1 ≤ F) (c l : ℕ) :
    chiDelta 1 q c l - chiDelta F q c l =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ pool (window 1 F) q, Conduct.zeta c l χ := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [chiDelta,chiDelta,sub_sub_sub_cancel_left,← mul_sub]
  congr 1
  simp only [pool,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun χ _ => ?_
  simp only [in_window (Nat.pos_of_ne_zero χ.conductor_ne_zero)]
  rcases le_or_gt (χ.conductor:ℝ) 1 with h|h
  · simp [h,h.trans hf,h.not_gt]
  · simp [h,h.not_ge]

theorem low_diff (hq : 0 < q) (hf : 1 ≤ F) (z : Data) (u : Region) :
    Csum z u 1 q - Csum z u F q =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ pool (window 1 F) q, conj (χ (z.c q)) * pairTwist z u χ := by
  simp only [Csum,domain,← sum_sub_distrib,← mul_sub,delta_window hq hf,pairTwist,
    rowTwist,twistI,mul_sum]
  rw [sum_comm (s := pool (window 1 F) q)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := pool (window 1 F) q)]
  refine sum_congr rfl fun m _ => sum_congr rfl fun χ _ => ?_
  rw [Conduct.zeta,Nat.cast_mul,map_mul]
  ring

def localCost (X Z F U t : ℝ) := Z^2*F^2*(2*loss U t*X)

theorem one_modulus (p : Logs X Z) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (ha : l2 (box M) (z.α q) ≤ √M) (hb : l2 (box N) z.β ≤ √N)
    (ht : 0 ≤ t) (hu : 0 < U) (hf : 1 ≤ F)
    (hs : SW N (F*U) t z.β ∨ SW M (F*U) t (z.α q)) (hi : Segment N (u.I q))
    (hj : Segment M (u.J q)) (hh : Steady (u.h q))
    (hq : 0 < q) (hx : (q:ℝ) ≤ 2*X) :
    ‖Csum z u 1 q - Csum z u F q‖ ≤ (q.divisors.card:ℝ) * localCost (M*N) Z F U t / q := by
  have ht' := Nat.totient_pos.mpr hq
  have hl := loss_nn hu ht
  rw [low_diff hq hf,norm_mul,norm_inv,Complex.norm_natCast]
  have hb' (χ : DC q) (hχ : χ ∈ pool (window 1 F) q) :
      ‖conj (χ (z.c q))*pairTwist z u χ‖ ≤ (q.divisors.card:ℝ)*(2*loss U t*(M*N)) := by
    have hh' := mem_pool.mp hχ
    obtain ⟨hc,he⟩ := (in_window (upto_pos (mem_filter.mp hh').1)).mp hh'
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (pair_small hm hn ha hb ht hu hs hi hj hh hq (by exact_mod_cast hc) he)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ((sum_pos_bound hb').trans
    (mul_le_mul_of_nonneg_right (low_count hq (zero_le_one.trans hf)) (by positivity))))
    (by positivity)).trans ?_
  have he : (q.totient:ℝ)⁻¹ ≤ Z^2/q := by
    rw [le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv]
    exact p.phi hq hx
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by unfold localCost; ring)

theorem restoration (p : Logs (M*N) Z) (hm : 1 ≤ M) (hn : 1 ≤ N)
    (hq : 1 ≤ Q) (hx : Q ≤ M*N) (ht : 0 ≤ t) (hu : 0 < U) (hf : 1 ≤ F)
    (hz : z.Ok M N Q) (hr : u.Ok M N Q)
    (hs : ∀ q ∈ box Q, SW N (F*U) t z.β ∨ SW M (F*U) t (z.α q)) :
    rms Q (fun q => Csum z u 1 q - Csum z u F q) ≤
      Z^2 * localCost (M*N) Z F U t := by
  have hm' := zero_lt_one.trans_le hm; have hn' := zero_lt_one.trans_le hn
  have hq' := zero_lt_one.trans_le hq; have hl := loss_nn hu ht
  exact divisor_rms p hq' hx (by unfold localCost; positivity)
    (fun q hq => one_modulus p hm'.le hn'.le (hz.second q hq) hz.first ht hu hf
      (hs q hq) (hr.first q hq) (hr.second q hq) (hr.steady q hq) (pos_box hq)
      ((le_box hq'.le hq).trans (by gcongr)))
