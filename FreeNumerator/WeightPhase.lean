module

public import FreeNumerator.WeightTest
public import FreeNumerator.Moving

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


def gain (movingCut : Bool) (R : ℝ) := if movingCut then boundaryGain R else R
def saving (movingCut : Bool) (ω : ℝ) := if movingCut then 40*ω/47 else ω

lemma gain_range (mode : Bool) (hr : 1 ≤ R) : 1 ≤ gain mode R ∧ gain mode R ≤ R := by
  cases mode
  · exact ⟨hr,le_rfl⟩
  · exact boundary_range hr

theorem gain_eq (mode : Bool) (hx : 0 ≤ X) (ω : ℝ) :
    gain mode (X^ω) = X^(saving mode ω) := by
  cases mode
  · rfl
  · change (X^ω)^(40/47:ℝ) = X^(40*ω/47)
    rw [← rpow_mul hx]
    congr 1; ring

/-- false selects a rectangle, true allows an arbitrary monotone edge. -/
def Shape (mode : Bool) (M Q : ℝ) (u : Region) :=
  mode = false → ∀ q ∈ box Q, u.h q = fun _ => 2*M

def trial (z : Data) (u : Region) (ξ : ℕ → ℝ) (q : ℕ) : Trial :=
  ⟨z.c q,ξ q,u.I q,u.J q⟩

lemma mass_l1 (hn : 0 ≤ N) (hi : I ⊆ box N) (hb : l2 (box N) β ≤ √N) :
    ∑ n ∈ I, ‖β n‖ ≤ 2*N := by
  have hh : √((box N).card:ℝ) ≤ 2*√N := (sqrt_le_iff).mpr ⟨by positivity,by
    rw [mul_pow,sq_sqrt hn]; linarith [card_box hn]⟩
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => norm_nonneg _)).trans
    ((l2_l1 _ _).trans ((mul_le_mul hh hb (l2_nn ..) (by positivity)).trans_eq (by
      rw [mul_assoc,mul_self_sqrt hn])))

variable (hr : Room M N Q R) (hx : 16 ≤ M*N) (hl : Scale (((M*N)^2)^80) L)
  (hu : u.Ok M N Q) (hc : ∀ q ∈ box Q, (z.c q).Coprime q) (hb : l2 (box N) z.β ≤ √N)

include hr hx hl hu hc hb

theorem phase_price (hs : Shape mode M Q u) (ξ : ℕ → ℝ) :
    rms Q (moving M (cutoff (M*N)) z.β (trial z u ξ) u.h) ≤ L^25 * (M*N)/gain mode R := by
  have hq (q : ℕ) (hq : q ∈ box Q) : (trial z u ξ q).Ok M N q :=
    ⟨hc q hq,hu.first q hq,hu.second q hq⟩
  cases mode
  · have he (q : ℕ) (hq : q ∈ box Q) :
        moving M (cutoff (M*N)) z.β (trial z u ξ) u.h q =
        corrected M (cutoff (M*N)) z.β (trial z u ξ) q := by
      rw [moving,hs rfl q hq]
      exact domain_rectangle hr.mp.le (hu.second q hq) _ _ _
    rw [rms_congr he]
    exact (hr.rectangles (by linarith) hl hq hb).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hl.pow (by decide)) hr.xp.le) hr.rp.le)
  · exact hr.moving_rms hx hl ⟨hq,hu.steady⟩ hb

theorem phase_gap (ξ : ℕ → ℝ) :
    rms Q (fun q => moving M (cutoff (M*N)) z.β (trial z u ξ) u.h q -
      phaseH z u (cutoff (M*N)) q (ξ q)) ≤ L^7 * (M*N)/R := by
  have h := hr.frame le_rfl (by linarith) hl
  have hp := hr.qp; have hm := hr.mp; have hn := hr.np; have hl' := hl.pos; have ht := hr.rp
  have hd := debit_pos hm hp h.d
  refine (rms_const hp.le (B := 2*N * (L^5 * debit M Q (cutoff (M*N)) / Q))
    (by positivity) ?_).trans ?_
  · intro q hq
    unfold moving phaseH trial domain
    dsimp only
    rw [← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    have he := mass_l1 hn.le (hu.first q hq).sub hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (row_error h.low hp h.qx hq (hc q hq)
      ((hu.second _ hq).front _) hm h.d _ _) (norm_nonneg _)
  · have hg := (hr.budget le_rfl hr.r hr.qx).fixed
    rw [shortPrice,one_rpow,mul_one] at hg
    calc
      _ = 4*L^5*N*debit M Q (cutoff (M*N)) := by field_simp; ring
      _ ≤ 4*L^5*N*(6*(M/R)) := by gcongr
      _ = 24*L^5*(M*N)/R := by ring
      _ ≤ _ := by
        have h1 : 24*L^5 ≤ L^7 :=
          (mul_le_mul_of_nonneg_right (hl.extra (by norm_num)) (by positivity)).trans
            (by rw [← pow_succ']; exact hl.pow (by decide))
        gcongr

theorem phase_tail (hs : Shape mode M Q u) (ξ : ℕ → ℝ) :
    rms Q (fun q => phaseH z u (cutoff (M*N)) q (ξ q)) ≤
      L^26 * (M*N)/gain mode R := by
  let G := moving M (cutoff (M*N)) z.β (trial z u ξ) u.h
  let H := fun q => phaseH z u (cutoff (M*N)) q (ξ q)
  have he (q : ℕ) (_ : q ∈ box Q) : ‖H q‖ ≤ ‖G q‖ + ‖G q-H q‖ := by
    conv_lhs => rw [show H q = G q - (G q - H q) by abel]
    exact norm_sub_le ..
  refine (rms_pair he).trans ((add_le_add (phase_price hr hx hl hu hc hb hs ξ)
    (phase_gap hr hx hl hu hc hb ξ)).trans ?_)
  have hg := gain_range mode hr.r
  have ht := zero_lt_one.trans_le hg.1
  have hv := hr.xp; have hy := hl.pos
  have hh : L^7*(M*N)/R ≤ L^25*(M*N)/gain mode R := by
    gcongr; exact hl.one; decide; exact hg.2
  rw [pow_succ' L 25, mul_assoc L, mul_div_assoc L]
  exact (add_le_add le_rfl hh).trans (by rw [← two_mul]; gcongr; exact hl.extra (by norm_num))

theorem H_price (hs : Shape mode M Q u) (hA : 0 ≤ A)
    (ha : ∀ q ∈ box Q, FourierTest M A (z.α q)) :
    rms Q (Hsum z u (cutoff (M*N))) ≤ A*(L^26*(M*N) / gain mode R) := by
  have ht := zero_lt_one.trans_le (gain_range mode hr.r).1
  have hp := hr.xp
  exact weighted hr.qp hu hA ha (by positivity) (phase_tail hr hx hl hu hc hb hs)
