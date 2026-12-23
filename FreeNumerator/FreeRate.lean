module

public import FreeNumerator.Untwisted
public import FreeNumerator.BoxBounds

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


/-- The factor 40/47 converts the saving on rectangles to a saving
under a product cutoff. The last two constraints already allow for
a switch to counting at μ = θ + γ. -/
def analyticRate (α θ : ℝ) :=
  min (min ((16+38*α-69*θ)/94) (40*(76*α-37)/(47*78)))
    (min ((16-31*θ)/110) (20*(1-θ)/819))

def rate (α θ : ℝ) := max (α-θ) (analyticRate α θ)

variable {γ μ τ : ℝ}

theorem rate_pos (ha : 37/76 < α) (ht : θ < endpoint α) : 0 < rate α θ := by
  unfold endpoint at ht
  by_cases h : α ≤ θ
  · apply lt_max_of_lt_right
    unfold analyticRate
    apply lt_min <;> apply lt_min <;> linarith
  exact lt_max_of_lt_left (by linarith)

theorem rate_lt (ha : α ≤ 1) (ht : 0 < θ) : rate α θ < 1 := by
  rw [rate,max_lt_iff]
  exact ⟨by linarith,lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..))
    (by linarith : 20*(1-θ)/819 < 1)⟩

theorem stability (he : 0 ≤ η) : rate α θ - 2*η ≤ rate (α-η) (θ+η) := by
  unfold rate analyticRate
  rw [← max_sub_sub_right]
  refine max_le_max (by linarith) ?_
  have h (a b : ℝ) : min a b - 2*η = min (a-2*η) (b-2*η) := (min_sub_sub_right ..).symm
  rw [h,h,h]
  apply min_le_min <;> apply min_le_min <;> linarith

theorem analytic_margin (hg : γ ≤ analyticRate α θ) (hm : α ≤ μ)
    (ht : τ ≤ θ) (hu : μ ≤ θ+γ) :
    47/40*γ ≤ margin μ τ := by
  unfold analyticRate at hg
  rw [le_min_iff,le_min_iff,le_min_iff] at hg
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hg
  unfold margin
  apply le_min <;> apply le_min <;> linarith

theorem split_rate (hg : γ ≤ rate α θ) (hm : α ≤ μ) (ht : τ ≤ θ) (hp : 0 < γ) :
    τ + γ ≤ μ ∨ (μ ≤ 1 ∧ 47/40*γ ≤ margin μ τ) := by
  rcases le_total (θ+γ) μ with h|h
  · exact Or.inl (by linarith)
  rcases le_max_iff.mp hg with hd|ha
  · exact Or.inl (by linarith)
  have he : γ ≤ 20*(1-θ)/819 :=
    ha.trans ((min_le_right ..).trans (min_le_right ..))
  exact Or.inr ⟨by linarith,analytic_margin ha hm ht h⟩

lemma product_level (hx : 1 < M*N) (hq : 0 < Q) (hm : 0 < M)
    (h : theta0 M N Q + γ ≤ mu0 M N) :
    Q*(M*N)^γ ≤ M := by
  have hp := zero_lt_one.trans hx
  rw [theta0,mu0,div_add' _ _ _ (log_pos hx).ne',div_le_div_iff_of_pos_right (log_pos hx)] at h
  rw [← log_le_log_iff (by positivity) hm,log_mul hq.ne' (by positivity),log_rpow hp]
  exact h

lemma room_or_long (hm : 1 ≤ M) (hn : 0 < N) (hx : 1 < M*N) (hq : 1 ≤ Q)
    (hg : γ ≤ rate α θ) (hl : α ≤ mu0 M N) (ht : theta0 M N Q ≤ θ) (hp : 0 < γ) :
    Q*(M*N)^γ ≤ M ∨ Room M N Q ((M*N)^(47/40*γ)) := by
  have hM := zero_lt_one.trans_le hm
  rcases split_rate hg hl ht hp with h|⟨hu,hω⟩
  · exact Or.inl (product_level hx (zero_lt_one.trans_le hq) hM h)
  have hN : 1 ≤ N := by
    rw [mu0,div_le_iff₀ (log_pos hx),log_mul hM.ne' hn.ne'] at hu
    exact (Real.log_nonneg_iff hn).mp (by linarith)
  exact Or.inr (room_of_rate hm hN hq hx (by positivity) hω)
