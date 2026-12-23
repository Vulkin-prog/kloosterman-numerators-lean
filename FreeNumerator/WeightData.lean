module

public import FreeNumerator.WeightPhase
public import FreeNumerator.Totals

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

theorem principal (hq : 0 < q) (hc : c.Coprime q) (l : ℕ) :
    chiDelta 1 q c l = delta q c l := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (χ : DC q) : (χ.conductor:ℝ) ≤ 1 ↔ χ = 1 := by
    rw [eq_one_iff_conductor_eq_one,Nat.cast_le_one]
    have := χ.conductor_ne_zero
    omega
  simp only [chiDelta,delta,he,sum_ite_eq',sum_filter,mem_univ,ite_true,zeta,
    MulChar.one_apply (unit_nat hc),map_one,one_mul]
  by_cases hn : l.Coprime q
  · rw [MulChar.one_apply (unit_nat hn),ite_eq_left hn,mul_one]
  rw [MulChar.map_nonunit _ (fun h => hn ((isUnit_iff_coprime ..).mp h)),ite_eq_right hn,mul_zero]

theorem vanish (z : Data) (u : Region) (hf : 1 ≤ F) : Csum z u F 1 = 0 := by
  have he (l : ℕ) : chiDelta F 1 (z.c 1) l = 0 := by
    have hh (χ : DC 1) : χ = 1 := eq_one_iff_conductor_eq_one.mpr
      (Nat.eq_one_of_dvd_one χ.conductor_dvd_level)
    have ht (χ : DC 1) : (χ.conductor:ℝ) ≤ F := by rw [hh χ,conductor_one]; simpa using hf
    have h1 (χ : DC 1) : (χ.conductor:ℝ) ≤ 1 := by rw [hh χ,conductor_one]; norm_num
    rw [← delta_one (z.c 1) l,← principal (by decide : 0 < 1) (Nat.coprime_one_right _)]
    simp only [chiDelta,ht,h1]
  simp [Csum,domain,he]

/-- The assumptions are imposed at every modulus that occurs, including
the part above Q₀ in the last quadratic mean. -/
structure Valid (mode : Bool) (M N Q₀ A : ℝ) (z : Data) (u : Region) : Prop where
  pos : 0 ≤ A
  cop : ∀ q ∈ upto (2*Q₀), (z.c q).Coprime q
  beta : l2 (box N) z.β ≤ √N
  alpha : ∀ q ∈ upto (2*Q₀), l2 (box M) (z.α q) ≤ √M
  first : ∀ q ∈ upto (2*Q₀), Segment N (u.I q)
  second : ∀ q ∈ upto (2*Q₀), Segment M (u.J q)
  steady : ∀ q ∈ upto (2*Q₀), Steady (u.h q)
  rect : mode = false → ∀ q ∈ upto (2*Q₀), u.h q = fun _ => 2*M
  fourier : ∀ q ∈ upto (2*Q₀), FourierNorm M A (z.α q)

def cost (z : Data) (u : Region) (Q₀ F : ℝ) :=
  cumulative Q₀ (fun q => ‖Csum z u F q‖)

lemma subset_level (hq : 1 ≤ Q) (h : Q ≤ Q₀) : box Q ⊆ upto (2*Q₀) := by
  have hp := zero_lt_one.trans_le hq
  have ht := hp.trans_le h
  exact fun _ hh => (mem_upto (by positivity)).mpr
    ⟨pos_box hh,(le_box hp.le hh).trans (by gcongr)⟩

theorem Valid.extract (v : Valid mode M N Q₀ A z u) (hq : 1 ≤ Q) (h : Q ≤ Q₀) :
    z.Ok M N Q ∧ u.Ok M N Q ∧ Shape mode M Q u ∧
      ∀ q ∈ box Q, FourierTest M A (z.α q) := by
  have hh := subset_level hq h
  exact ⟨⟨fun _ h => v.cop _ (hh h),v.beta,fun _ h => v.alpha _ (hh h)⟩,
    ⟨fun _ h => v.first _ (hh h),fun _ h => v.second _ (hh h),fun _ h => v.steady _ (hh h)⟩,
    fun he _ h => v.rect he _ (hh h),fun _ h => (v.fourier _ (hh h)).test⟩

theorem cost_bound (h0 : 1 ≤ Q₀) (hf : 1 ≤ F) (hb : 0 ≤ B)
    (h : ∀ Q : ℝ, 1 ≤ Q → Q ≤ Q₀ → rms Q (Csum z u F) ≤ B) :
    cost z u Q₀ F ≤ (4*log Q₀+5)*B := by
  unfold cost
  exact cumulative_bound h0 (fun _ => norm_nonneg _)
    (by rw [vanish z u hf,norm_zero]) hb fun Q hq hQ =>
      by rw [measureQ_rms (zero_le_one.trans hq)]; exact h Q hq hQ
