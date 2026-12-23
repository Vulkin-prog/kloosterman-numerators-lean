module

public import FreeNumerator.LongRate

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


/-- The four inequalities giving the available saving R, in multiplicative form. -/
structure Room (M N Q R : ℝ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  r : 1 ≤ R
  side : N^(37/39:ℝ)*R^2 ≤ M
  large : Q^69*R^80 ≤ M^54*N^16
  small : Q^15*R^80 ≤ N^16
  short : R^34 ≤ N

def shortPrice (M R K : ℝ) := M/R*K^(-(13/40:ℝ))
def boundaryGain (R : ℝ) := R^(40/47:ℝ)

namespace Room

variable (h : Room M N Q R)
include h
lemma mp : 0 < M := zero_lt_one.trans_le h.m
lemma np : 0 < N := zero_lt_one.trans_le h.n
lemma qp : 0 < Q := zero_lt_one.trans_le h.q
lemma rp : 0 < R := zero_lt_one.trans_le h.r
lemma xone : 1 ≤ M*N := one_le_mul_of_one_le_of_one_le h.m h.n
lemma xp : 0 < M*N := mul_pos h.mp h.np

theorem mono (hq : 1 ≤ T) (hT : T ≤ Q) : Room M N T R := by
  have hp := zero_lt_one.trans_le hq
  exact ⟨h.m,h.n,hq,h.r,h.side,le_trans (by gcongr) h.large,le_trans (by gcongr) h.small,h.short⟩

theorem logs : 0 ≤ log Q ∧ 0 ≤ log M ∧ 0 ≤ log N ∧ 0 ≤ log R ∧
    37*log N+78*log R ≤ 39*log M ∧ 69*log Q+80*log R ≤ 54*log M+16*log N ∧
    15*log Q+80*log R ≤ 16*log N ∧ 34*log R ≤ log N := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  have ha := log_le_log (by positivity) h.side
  have hb := log_le_log (by positivity) h.large
  have hc := log_le_log (by positivity) h.small
  have hd := log_le_log (by positivity) h.short
  simp (disch := positivity) only [log_mul,log_pow,log_rpow,Nat.cast_ofNat] at ha hb hc hd
  exact ⟨log_nonneg h.q,log_nonneg h.m,log_nonneg h.n,log_nonneg h.r,by linarith,hb,hc,hd⟩

theorem ratio : Q/M ≤ (M*N)^(1/76:ℝ) := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  take_logs; linarith

theorem mmin : (M*N)^(37/76:ℝ) ≤ M := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  take_logs; linarith

theorem qx : Q ≤ M*N := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  take_logs; linarith

theorem gain : R ≤ (M*N)^(1/64:ℝ) := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  take_logs; linarith

theorem gainM : R^2 ≤ M := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  take_logs; linarith

theorem free : freeRate Q N (cutoff (M*N)) ≤ 3*R⁻¹ := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  rw [freeRate,cutoff_rate h.xp,show 3*R⁻¹ = R⁻¹ + R⁻¹ + R⁻¹ by ring]
  unfold primary
  apply add_le_add
  · apply add_le_add <;> take_logs <;> linarith
  · take_logs; linarith

theorem lower (hK : 1 ≤ K) (hKR : K ≤ R) : 1 ≤ M/K := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  have hk := zero_lt_one.trans_le hK; have ek := log_nonneg hK; have ekr := log_le_log hk hKR
  take_logs; linarith

theorem base_price (hK : 1 ≤ K) (hKR : K ≤ R) :
    baseline (M*N) M ≤ shortPrice M R K := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  have hk := zero_lt_one.trans_le hK; have ek := log_nonneg hK; have ekr := log_le_log hk hKR
  unfold baseline shortPrice; take_logs; linarith

theorem upper_price (hK : 1 ≤ K) (hKR : K ≤ R) (hP : M/K ≤ Q) :
    Triangle Q (M/K) N ∧ M/K * triRate Q (M/K) N ≤ shortPrice M R K := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  have hk := zero_lt_one.trans_le hK; have ek := log_nonneg hK; have ekr := log_le_log hk hKR
  refine ⟨⟨h.lower hK hKR,h.n,hP,?_,?_⟩,?_⟩
  · take_logs; linarith
  · take_logs; linarith
  · unfold triRate shortPrice; take_logs; linarith

theorem lower_price (hK : 1 ≤ K) (hKR : K ≤ R) (hP : Q ≤ M/K) (hQ : N^(37/39:ℝ) ≤ Q) :
    Triangle Q Q N ∧ Q * triRate Q Q N ≤ shortPrice M R K := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  have hk := zero_lt_one.trans_le hK; have ek := log_nonneg hK; have ekr := log_le_log hk hKR
  have hv := log_le_log hq hP
  rw [log_div hm.ne' hk.ne'] at hv
  refine ⟨⟨h.q,h.n,le_rfl,hQ,?_⟩,?_⟩
  · take_logs; linarith
  · unfold triRate shortPrice; take_logs; linarith

theorem very_small (hK : 1 ≤ K) (hKR : K ≤ R) (hQ : Q ≤ N^(37/39:ℝ)) :
    Q ≤ shortPrice M R K := by
  have hm := h.mp; have hn := h.np; have hq := h.qp; have hr := h.rp
  obtain ⟨eq',em,en,er,es,eb,ea,ed⟩ := h.logs
  have hk := zero_lt_one.trans_le hK; have ek := log_nonneg hK; have ekr := log_le_log hk hKR
  have hu := log_le_log hq hQ
  rw [log_rpow hn] at hu
  unfold shortPrice; take_logs; linarith
