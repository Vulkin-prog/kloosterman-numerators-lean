module

public import FreeNumerator.Bad

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


def primes (P : Finset ℕ) (n : ℕ) := P.filter (n.Coprime ·)

def inner (d : Block) (Q H : ℝ) (lam : ℕ → ℂ) (n : ℕ) :=
  ∑ s ∈ box Q with n.Coprime s, lam s * d.waves H s n

def full (d : Block) (Q N H : ℝ) (lam β : ℕ → ℂ) :=
  ∑ n ∈ box N, β n * inner d Q H lam n

theorem ampl_id (hn : 0 < n) (P : Finset ℕ) (Q H : ℝ) (d : Block) (lam : ℕ → ℂ) :
    ∑ x ∈ range n, cell P Q H d lam n x =
      ((primes P n).card:ℂ) * inner d Q H lam n := by
  rw [show (∑ x ∈ range n, cell P Q H d lam n x) = ∑ i ∈ idx Q P, ampl d H lam n i from
    sum_fiberwise_of_maps_to (fun i _ => resid_mem hn i) _,idx,sum_product,sum_comm]
  rw [← nsmul_eq_mul,← sum_const]
  unfold primes
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [inner,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun s _ => ?_
  dsimp only [ampl,prod]
  simp only [Nat.coprime_mul_iff_right, ite_and]
  split_ifs <;> rfl

theorem amp_cell (h : Stage d P X Q N H U R) (hn : n ∈ box N)
    (hc : U ≤ L * (primes P n).card) (lam : ℕ → ℂ) :
    U^2 * ‖inner d Q H lam n‖^2 ≤
    L^2*(2*N) * ∑ x ∈ range n, ‖cell P Q H d lam n x‖^2 := by
  have hn' := pos_box hn
  have hp := h.up
  have he : ‖∑ x ∈ range n, cell P Q H d lam n x‖^2 ≤
      2*N * ∑ x ∈ range n, ‖cell P Q H d lam n x‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
      (sum_sq_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    rw [card_range]; exact le_box h.np.le hn
  rw [ampl_id hn',norm_mul,Complex.norm_natCast,mul_pow] at he
  rw [mul_assoc (L^2)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hc 2) (sq_nonneg _)).trans
    (by rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left he (sq_nonneg _))

/-- The counting version of the first Cauchy inequality, with denominator cleared. -/
theorem amplify (h : Stage d P X Q N H U R) 
    (hc : ∀ n ∈ box N, U ≤ L * (primes P n).card)
    (lam : ℕ → ℂ) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N) :
    U^2 * ‖full d Q N H lam β‖^2 ≤ 2 * N^2 * L^2 * W P Q N H d lam := by
  have hn := h.np
  refine (mul_le_mul_of_nonneg_left ((PrimeVariance.cauchy_sum (box N) β
    (inner d Q H lam)).trans (mul_le_mul_of_nonneg_right hb (by positivity))) (sq_nonneg U)).trans ?_
  have hi := sum_le_sum (s := box N) fun n hn => amp_cell h hn (hc _ hn) lam
  simp only [← mul_sum _ _ (U^2),← mul_sum _ _ (L^2*(2*N))] at hi
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hi hn.le).trans ?_
  unfold W; apply le_of_eq; ring

def budget (Q N U H R : ℝ) :=
  (N*Q*U*H^2 + Q^2*U*H^2) + Q*U*√(√(main7 Q U H R))

theorem square_bound (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) :
    W P Q N H d lam ≤ L^8 * budget Q N U H R := by
  have hn := h.np; have hq := h.qp; have hu := h.up
  have hh := norm_add_le (diag P Q N H d lam + err P Q N H d lam) (offSum P Q N H d lam)
  rw [← split h lam,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W_nn ..)] at hh
  refine (hh.trans <| add_le_add ((norm_add_le ..).trans
    (add_le_add (diagonal h hL hw) (errors h hL hw))) (off_sum_bound h hL hw)).trans ?_
  unfold budget
  rw [mul_add,mul_add]
  simp only [← mul_assoc]
  have h2 := hL.pow (by decide : 2 ≤ 8); have h3 := hL.pow (by decide : 3 ≤ 8)
  gcongr
