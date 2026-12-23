module

public import FreeNumerator.Cumulative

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


def mu0 (M N : ℝ) := log M / log (M*N)
def theta0 (M N Q : ℝ) := log Q / log (M*N)
def endpoint (μ : ℝ) := (16+38*μ)/69
def margin (μ θ : ℝ) :=
  min (min ((16+38*μ-69*θ)/80) ((16*(1-μ)-15*θ)/80))
    (min ((76*μ-37)/78) ((1-μ)/34))
def omega0 (M N Q : ℝ) := margin (mu0 M N) (theta0 M N Q)

/-- The cumulative range, with all constants uniform in the lengths and the level. -/
structure Distribution (M N Q ε : ℝ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  x : 16 ≤ M*N
  lo : 37/76+ε ≤ mu0 M N
  hi : mu0 M N ≤ 16/31
  level : Q ≤ (M*N)^(endpoint (mu0 M N)-ε)

lemma theta_le (hx : 1 < M*N) (hq : 0 < Q) (ht : Q ≤ (M*N)^θ) :
    theta0 M N Q ≤ θ := by
  rw [theta0,div_le_iff₀ (log_pos hx),← log_rpow (zero_lt_one.trans hx)]
  exact log_le_log hq ht

lemma margin_floor (he : 0 ≤ ε) (hm : 37/76+ε ≤ μ) (hM : μ ≤ 16/31)
    (ht : θ ≤ endpoint μ-ε) : 3/16*ε ≤ margin μ θ := by
  unfold endpoint at ht
  unfold margin
  apply le_min <;> apply le_min <;> linarith

theorem room_of_rate (hm : 1 ≤ M) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hx : 1 < M*N)
    (hω : 0 ≤ ω) (hh : ω ≤ omega0 M N Q) : Room M N Q ((M*N)^ω) := by
  have hp := zero_lt_one.trans_le hm; have ht := zero_lt_one.trans_le hn
  have hv := zero_lt_one.trans_le hq
  have hl := log_pos hx
  have he : mu0 M N * (log M+log N) = log M := by
    rw [← log_mul hp.ne' ht.ne',mu0,div_mul_cancel₀ _ hl.ne']
  have he' : theta0 M N Q * (log M+log N) = log Q := by
    rw [← log_mul hp.ne' ht.ne',theta0,div_mul_cancel₀ _ hl.ne']
  unfold omega0 margin at hh
  rw [le_min_iff,le_min_iff,le_min_iff] at hh
  obtain ⟨⟨a,b⟩,c,d⟩ := hh
  rw [log_mul hp.ne' ht.ne'] at hl
  have h1 := mul_le_mul_of_nonneg_right a hl.le
  have h2 := mul_le_mul_of_nonneg_right b hl.le
  have h3 := mul_le_mul_of_nonneg_right c hl.le
  have h4 := mul_le_mul_of_nonneg_right d hl.le
  refine ⟨hm,hn,hq,one_le_rpow hx.le hω,?_,?_,?_,?_⟩ <;> take_logs <;> linarith

namespace Distribution

variable (h : Distribution M N Q₀ ε)
include h

lemma xp : 0 < M*N := by linarith [h.x]
lemma xgt : 1 < M*N := by linarith [h.x]
lemma qp : 0 < Q₀ := zero_lt_one.trans_le h.q

lemma theta : theta0 M N Q₀ ≤ endpoint (mu0 M N)-ε :=
  theta_le h.xgt h.qp h.level

theorem saved (he : 0 ≤ ε) : 3/16*ε ≤ omega0 M N Q₀ :=
  margin_floor he h.lo h.hi h.theta

theorem room (he : 0 ≤ ε) : Room M N Q₀ ((M*N)^omega0 M N Q₀) :=
  room_of_rate h.m h.n h.q h.xgt ((by positivity : 0 ≤ 3/16*ε).trans (h.saved he)) le_rfl
