module

public import FreeNumerator.WeightData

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


lemma sum_log (p : Logs X Z) (hq : 1 ≤ Q) (hx : Q ≤ X) :
    4*Real.log Q + 5 ≤ Z := by
  have hp := zero_lt_one.trans_le hq
  have h := Real.log_le_log hp (by linarith : Q ≤ 2*X)
  linarith [p.log,Real.log_nonneg hq]

lemma gain_rate (hr : Room M N Q R) (hn : (M*N)^(15/31:ℝ) ≤ N)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ)) :
    √(1/F + weight M Q * (cutoff (M*N) / N)) ≤ 2/√F := by
  have hp := zero_lt_one.trans_le hf
  have hx := hr.xp; have he := hr.np
  have hd := cutoff_pos hx
  have hc := standard_cuts hr hn hf hf' le_rfl
  have hh : weight M Q * F * cutoff (M*N) ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_right hc.fw hd.le) (le_trans ?_ hn)
    unfold cutoff
    rw [← rpow_add hx]
    exact rpow_le_rpow_of_exponent_le hr.xone (by norm_num)
  have ht : weight M Q * (cutoff (M*N) / N) ≤ 1/F := by
    rw [← mul_div_assoc,div_le_div_iff₀ he hp,mul_right_comm,one_mul]; exact hh
  refine (sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [div_pow,sq_sqrt hp.le]
  exact (add_le_add le_rfl ht).trans (by rw [← add_div]; gcongr; norm_num)

theorem comparison (hr : Room M N Q R) (hn : (M*N)^(15/31:ℝ) ≤ N)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ)) (hz : z.Ok M N Q)
    (hu : u.Ok M N Q) :
    rms Q (fun q => Csum z u F q - Hsum z u (cutoff (M*N)) q) ≤
      logarithm (M*N)^9 * (M*N)/√F := by
  have p := logarithm_logs hr.xone
  have hp := zero_lt_one.trans_le hf
  have hx := hr.xp
  have hd : cutoff (M*N) ≤ 2*(M*N) :=
    (rpow_le_self_of_one_le hr.xone (by norm_num : (1/16:ℝ) ≤ 1)).trans (by linarith)
  refine (transfer (standardRange hr.m hr.n hr.q hr.qx)
    (standard_cuts hr hn hf hf' le_rfl) hr.xone hd hz hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (gain_rate hr hn hf hf') (by positivity)).trans ?_
  calc
    _ = 2*logarithm (M*N)^8*(M*N)/√F := by ring
    _ ≤ _ := by
      rw [pow_succ' _ 8]
      gcongr; exact p.extra (by norm_num)

def cutPrice (X A F R L : ℝ) :=
  A * (L^26*X/R) + logarithm X^9 * X/√F

theorem dyad_cut (hr : Room M N Q R) (hx : 16 ≤ M*N)
    (hl : Scale (((M*N)^2)^80) L) (hn : (M*N)^(15/31:ℝ) ≤ N)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ))
    (hz : z.Ok M N Q) (hu : u.Ok M N Q) (hs : Shape mode M Q u)
    (hA : 0 ≤ A) (ha : ∀ q ∈ box Q, FourierTest M A (z.α q)) :
    rms Q (Csum z u F) ≤ cutPrice (M*N) A F (gain mode R) L := by
  have h₁ := H_price hr hx hl hu hz.cop hz.first hs hA ha
  have h₂ := comparison hr hn hf hf' hz hu
  refine le_trans (rms_pair ?_) (add_le_add h₁ h₂)
  intro q _
  exact (le_of_eq (congrArg norm (add_sub_cancel ..).symm)).trans (norm_add_le ..)

theorem cut_total (hr : Room M N Q₀ R) (hx : 16 ≤ M*N)
    (hl : Scale (((M*N)^2)^80) L) (hn : (M*N)^(15/31:ℝ) ≤ N)
    (hf : 1 ≤ F) (hf' : F ≤ (M*N)^(15/608:ℝ)) (v : Valid mode M N Q₀ A z u) :
    cost z u Q₀ F ≤ A * (L^28*(M*N)/gain mode R) + logarithm (M*N)^10*(M*N)/√F := by
  have hp := hr.xp; have hA := v.pos; have hy := hl.pos
  have hR := zero_lt_one.trans_le (gain_range mode hr.r).1
  have p := logarithm_logs hr.xone
  have hZ := p.pos
  have hF := zero_lt_one.trans_le hf
  have hh (Q : ℝ) (hq : 1 ≤ Q) (hq' : Q ≤ Q₀) :
      rms Q (Csum z u F) ≤ cutPrice (M*N) A F (gain mode R) L := by
    obtain ⟨hz,hu,hs,ha⟩ := v.extract hq hq'
    exact dyad_cut (hr.mono hq hq') hx hl hn hf hf' hz hu hs hA ha
  refine (cost_bound hr.q hf (by unfold cutPrice; positivity) hh).trans ?_
  have hL := (hr.frame le_rfl (by linarith) hl).low
  have hd := absorb_dyads hL hr.q (hr.qx.trans (le_self_pow₀ hr.xone (by decide)))
  rw [cutPrice,mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_right (sum_log p hr.q hr.qx) (by positivity)).trans_eq (by ring))

/-- First assertion of Theorem 12.1. The implicit loss in the second
term is absolute, and the loss exponent in the first term is arbitrary. -/
theorem thm_12_1_cut (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q₀ ε F A : ℝ} {mode : Bool} {z : Data} {u : Region},
      0 ≤ ε → Distribution M N Q₀ ε →
      1 ≤ F → F ≤ (M*N)^(15/608:ℝ) → Valid mode M N Q₀ A z u →
      cost z u Q₀ F ≤ M*N * (C * A * (M*N)^(-saving mode (omega0 M N Q₀)+η)
        + logarithm (M*N)^10 / √F) := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (2*80) 28 (by decide) hη
  refine ⟨C,hC,fun {M N Q₀ ε F A mode z u} he hr hf hf' v => ?_⟩
  have ht := hr.room he
  have hx := hr.xp; have hp := v.pos; have hc := zero_lt_one.trans_le hC
  obtain ⟨L,hL,hb⟩ := h _ (by linarith [hr.x] : 2 ≤ M*N)
  rw [pow_mul] at hL
  refine (cut_total ht hr.x hL (n_floor hr.m hr.n hr.xgt hr.hi) hf hf' v).trans ?_
  rw [gain_eq _ hx.le,mul_add (M*N)]
  refine add_le_add ?_ (le_of_eq (by ring))
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb hx.le) (by positivity)) hp) ?_
  rw [rpow_add hx, rpow_neg hx.le]
  exact le_of_eq (by ring)
