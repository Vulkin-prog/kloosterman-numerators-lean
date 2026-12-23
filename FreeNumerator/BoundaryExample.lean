module

public import FreeNumerator.SharpMean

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



/-- The active constraint for balanced lengths throughout the upper
half of the range. -/
theorem balanced_rate (hm : 1 < M) (hθ : 1/2 ≤ theta0 M M Q) :
    omega0 M M Q = (35-69*theta0 M M Q)/80 := by
  have hp := zero_lt_one.trans hm
  have hv : mu0 M M = 1/2 := by
    rw [mu0,log_mul hp.ne' hp.ne',div_eq_iff (by linarith [log_pos hm])]
    ring
  rw [omega0,hv,margin]
  have h1 : (16+38*(1/2)-69*theta0 M M Q)/80 = (35-69*theta0 M M Q)/80 := by ring
  rw [h1]
  have h2 : (35-69*theta0 M M Q)/80 ≤ (16*(1-1/2)-15*theta0 M M Q)/80 := by linarith
  rw [min_eq_left h2,min_eq_left (le_min (by linarith) (by linarith))]

theorem balanced_edge (h : 4 ≤ M) :
    Distribution M M M (1/138) ∧ omega0 M M M = 1/160 := by
  have hp : 0 < M := by linarith
  have hM : 1 < M := by linarith
  have hv : mu0 M M = 1/2 := by
    rw [mu0,log_mul hp.ne' hp.ne',div_eq_iff (by linarith [log_pos hM])]
    ring
  have ht : theta0 M M M = 1/2 := hv
  constructor
  · refine ⟨hM.le,hM.le,hM.le,by nlinarith,by rw [hv]; norm_num,by rw [hv]; norm_num,?_⟩
    rw [hv,endpoint]
    take_logs; linarith
  rw [balanced_rate hM ht.ge,ht]; norm_num

def size (q : ℕ) := q^320

set_option exponentiation.threshold 400 in
lemma size_le (hq : 4 ≤ q) : 2*(q:ℝ) ≤ size q := by
  have hl : q^2 ≤ size q :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 320)
  exact_mod_cast (show 2*q ≤ size q by
    have hh : 2 ≤ q := by omega
    exact (by rw [sq] at hl; exact (Nat.mul_le_mul_right q hh).trans hl))

theorem design (hq : 4 ≤ q) (hX : X = (size q:ℝ)*size q) :
    4 ≤ (size q:ℝ) ∧ (q:ℝ) ≤ X ∧ X^(1/1280:ℝ) ≤ (q:ℝ)/2 ∧
      (q:ℝ)/2 ≤ X^(1/640:ℝ) ∧ √(q:ℝ) ≤ X^(1/1280:ℝ) := by
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hm := size_le hq
  have hp : 0 < (q:ℝ) := by linarith
  have hl : log 2 + log 2 ≤ log (q:ℝ) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    exact log_le_log (by norm_num) (by linarith)
  refine ⟨by linarith,by rw [hX]; nlinarith,?_⟩
  rw [hX,size]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> take_logs <;> linarith [log_pos (by norm_num : (1:ℝ) < 2)]

variable {κ : ℝ}

/-- The two candidate errors after multiplying by √F. -/
lemma cheaper (hx : 16 ≤ X) (he : 0 < ε) (he' : ε ≤ 1/640) (hk : 2560*ε ≤ κ)
    (hK : 1 ≤ K) (hT : 0 < T) (hB : ell X^B ≤ K*X^ε)
    (hL : 16*T*(1+K) < X^ε) (hf : X^(1/1280:ℝ) ≤ F) (hf' : F ≤ X^(1/640:ℝ))
    (ha : A ≤ X^(1/1280:ℝ)) :
    T*X*(A*X^(-(1/320:ℝ)) + ell X^B/F^(1/2+κ)) < X/(16*√F) := by
  have hp : 0 < X := by linarith
  have hl : 0 < F := lt_of_lt_of_le (by positivity) hf
  have hk' : 0 < κ := by linarith
  have hn := log_nonneg (by linarith : 1 ≤ X)
  have he1 : A*X^(-(1/320:ℝ))*√F ≤ 1/X^ε := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
      (sqrt_nonneg _)).trans ?_
    have ht := log_le_log hl hf'
    rw [log_rpow hp] at ht
    take_logs
    linarith [mul_le_mul_of_nonneg_right he' hn]
  have he2 : ell X^B/F^(1/2+κ)*√F ≤ K/X^ε := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB (by positivity))
      (sqrt_nonneg _)).trans ?_
    have ht := log_le_log (by positivity) hf
    rw [log_rpow hp] at ht
    have hk0 := zero_lt_one.trans_le hK
    take_logs
    linarith [mul_le_mul_of_nonneg_left ht hk'.le,mul_le_mul_of_nonneg_right hk hn]
  have hh : 1/X^ε+K/X^ε < 1/(16*T) := by
    rw [← add_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [lt_div_iff₀ (by positivity)]
  have he3 := mul_lt_mul_of_pos_left ((add_le_add he1 he2).trans_lt hh)
    (by positivity : 0 < 16*T*X)
  rw [show 16*T*X*(1/(16*T))=X by field_simp] at he3
  linarith
