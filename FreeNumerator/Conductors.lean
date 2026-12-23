module

public import FreeNumerator.TransferDomain

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}
variable {z : Data} {b : Layer ι} {V : ℕ → Finset ℕ} {S : Finset ℕ}


/-- Lower bound on the complementary length from the upper bound on μ₀. -/
theorem n_floor (hm : 1 ≤ M) (hn : 1 ≤ N) (hx : 1 < M*N)
    (ht : mu0 M N ≤ 16/31) : (M*N)^(15/31:ℝ) ≤ N := by
  have hp := zero_lt_one.trans_le hm; have hq := zero_lt_one.trans_le hn
  rw [mu0,div_le_iff₀ (log_pos hx),log_mul hp.ne' hq.ne'] at ht
  take_logs; linarith

theorem standard_cuts (h : Room M N Q R) (hn : (M*N)^(15/31:ℝ) ≤ N)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ)) (hd : (M*N)^(1/16:ℝ) ≤ D) :
    Cuts M N (weight M Q) F ((M*N)^(23/608:ℝ)) D := by
  have hm := h.mp; have hn' := h.np
  have hl := log_nonneg h.m; have hr := log_nonneg h.n
  have he : weight M Q ≤ (M*N)^(1/76:ℝ) :=
    max_le (one_le_rpow h.xone (by norm_num)) h.ratio
  refine ⟨hf,?_,?_,?_,?_⟩
  · exact (mul_le_mul he hf' (zero_le_one.trans hf) (by positivity)).trans (by take_logs; linarith)
  · exact le_trans (by take_logs; linarith) h.mmin
  · exact le_trans (by take_logs; linarith) hn
  · exact le_trans ((mul_le_mul_of_nonneg_right hf' (by positivity)).trans
      (by take_logs; linarith)) hd

theorem weight_le (hm : 0 ≤ M) (hq : 0 ≤ Q) : weight M Q ≤ 1 + Q/M :=
  max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)

/-- Proposition 11.1. The proof allows F up to X^(15/608), a larger
range than X^(1/64), and the power remainder is absorbed. -/
theorem prop_11_1 (h : Distribution M N Q 0)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ))
    (hd : (M*N)^(1/16:ℝ) ≤ D) (hd' : D ≤ M*N)
    (hz : z.Ok M N Q) {u : Region} (hu : u.Ok M N Q) :
    rms Q (fun q => Csum z u F q - Hsum z u D q) ≤
      logarithm (M*N)^8 * (M*N) *
        (1/√F + √((1+Q/M)*D/N)) := by
  have hr := h.room le_rfl
  have hm := hr.mp; have hn := hr.np; have hq := hr.qp
  have hp := zero_lt_one.trans_le hf
  have hd0 : 0 < D := (rpow_pos_of_pos h.xp _).trans_le hd
  have hc := standard_cuts hr (n_floor h.m h.n h.xgt h.hi) hf hf' hd
  refine (transfer (standardRange h.m h.n h.q hr.qx) hc hr.xone
    (by linarith [h.x]) hz hu).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := weight_le hm.le hq.le
  refine (sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [add_sq,div_pow,sq_sqrt hp.le,one_pow,sq_sqrt (by positivity)]
  have hw : weight M Q * (D/N) ≤ (1+Q/M)*D/N := by rw [← mul_div_assoc]; gcongr
  linarith [show 0 ≤ 2*(1/√F)*√((1+Q/M)*D/N) by positivity]

lemma original_window (hx : 1 ≤ X) (hf : F ≤ X^(1/64:ℝ)) :
    F ≤ X^(15/608:ℝ) := hf.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
