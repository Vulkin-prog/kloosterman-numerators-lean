module

public import FreeNumerator.PartialCost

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
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
open FreeNumerator.Tree
variable {h : ℕ → ℝ} {hs : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℂ}


theorem rms_abs (Q : ℝ) (f : ℕ → ℂ) : rms Q (magnitude f) = rms Q f :=
  by rw [rms,rms,mag_l2]

theorem rms_pair {f g h : ℕ → ℂ} (ht : ∀ q ∈ box Q, ‖f q‖ ≤ ‖g q‖ + ‖h q‖) :
    rms Q f ≤ rms Q g + rms Q h := by
  refine le_trans (rms_mono (g := fun q => magnitude g q + magnitude h q) ?_)
    ((rms_add ..).trans_eq (by rw [rms_abs,rms_abs]))
  intro q hq; unfold magnitude
  rw [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact ht q hq

theorem rms_plus {f g : ℕ → ℂ} (hp : 0 ≤ Q) (hb : 0 ≤ B)
    (ht : ∀ q ∈ box Q, ‖f q‖ ≤ ‖g q‖ + B) : rms Q f ≤ rms Q g + 2*Q*B := by
  have he : ‖(B:ℂ)‖ = B := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  exact (rms_pair (g := g) (h := fun _ => B) fun q hq => by rw [he]; exact ht q hq).trans
    (add_le_add le_rfl (rms_const hp hb fun _ _ => he.le))

def moving (M D : ℝ) (β : ℕ → ℂ) (z : ℕ → Trial) (hs : ℕ → ℕ → ℝ) (q : ℕ) :=
  domain β (z q).I (z q).J (hs q) (residual M D (z q).ξ q (z q).c)

namespace Mesh
def fringeAt (M D : ℝ) (β : ℕ → ℂ) (z : ℕ → Trial) (hs : ℕ → ℕ → ℝ) (i q : ℕ) :=
  fringe M β (z q).I (z q).J (hs q) (residual M D (z q).ξ q (z q).c) i

def layerAt (M D : ℝ) (β : ℕ → ℂ) (z : ℕ → Trial) (hs : ℕ → ℕ → ℝ) (i q : ℕ) :=
  layer M β (z q).I (z q).J (hs q) (residual M D (z q).ξ q (z q).c) i

def outlay (L M N R : ℝ) := L^22 * (M*N)/boundaryGain R

variable (hr : Room M N Q R) (hx : 16 ≤ M*N) (hL : Scale (((M*N)^2)^80) L)
  (hg : Good M N Q z hs) (hb : l2 (box N) β ≤ √N)
include hr hx hL hg hb

theorem base_rms :
    rms Q (corrected M (cutoff (M*N)) β (fun q => baseTrial M (z q) (hs q))) ≤ outlay L M N R := by
  have hh (q : ℕ) (hq : q ∈ box Q) : (baseTrial M (z q) (hs q)).Ok M N q :=
    ⟨(hg.ok q hq).cop,base_segment (hg.steady q hq) (hg.ok q hq).first M,(hg.ok q hq).second⟩
  have hp := hr.xp; have he := boundary_pos hr.rp; have hl := hL.pos
  refine (hr.rectangles (by linarith) hL hh hb).trans ?_
  unfold outlay
  have hh' := (boundary_range hr.r).2
  gcongr; exact hL.one; decide

theorem layer_rms (hi : (2:ℝ)^i ≤ boundaryGain R) :
    rms Q (layerAt M (cutoff (M*N)) β z hs i) ≤ outlay L M N R := by
  have hm := hi.trans ((boundary_range hr.r).2.trans
    ((le_self_pow₀ hr.r (by decide : (2:ℕ) ≠ 0)).trans hr.gainM))
  apply hr.assemblies (by linarith) hL (one_le_pow₀ (by norm_num)) hi
    (step_pieces hg hr.mp.le hm) (axis_card i).le hb
  intro q _
  unfold layerAt layer
  exact norm_sum_le ..

theorem fringe_rms (hi : (2:ℝ)^i ≤ boundaryGain R) (hi' : boundaryGain R ≤ 2*2^i) :
    rms Q (fringeAt M (cutoff (M*N)) β z hs i) ≤ outlay L M N R + outlay L M N R := by
  let f (q : ℕ) : ℂ := tailMass M (cutoff (M*N)) β (z q) (hs q) q i
  have ht := hi.trans ((boundary_range hr.r).2.trans
    ((le_self_pow₀ hr.r (by decide : (2:ℕ) ≠ 0)).trans hr.gainM))
  have fe (q : ℕ) : ‖f q‖ = tailMass M (cutoff (M*N)) β (z q) (hs q) q i := by
    rw [show f q = ((tailMass M (cutoff (M*N)) β (z q) (hs q) q i : ℝ):ℂ) from rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold tailMass; positivity)]
  have he : rms Q f ≤ outlay L M N R := hr.assemblies (by linarith) hL
    (one_le_pow₀ (by norm_num)) hi (rest_pieces hg hr.mp.le ht) (axis_card i).le
    (by simpa using hb : l2 (box N) (magnitude β) ≤ √N) (fun q _ => (fe q).le)
  have hl := hL.pos; have hq := hr.qp; have hv := hr.xp; have hp := boundary_pos hr.rp
  have hd := hr.frame le_rfl (by linarith) hL
  refine le_trans (rms_plus (g := f) (B := 16*L*(M*N)/(Q*2^i)) hq.le (by positivity) ?_)
    (add_le_add he ?_)
  · intro q h
    rw [fe]
    exact fringe_cost hd.low hq hd.qx h hr.mp hr.np.le (cutoff_one hr.xone)
      (window_width hx hr.mmin) ht (hg.ok q h) hb _
  · unfold outlay
    have hu : 64*L ≤ L^22 :=
      (mul_le_mul_of_nonneg_right (hL.extra (by norm_num)) hl.le).trans
        (by rw [← sq]; exact hL.pow (by decide))
    rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left hi' (by positivity)) ?_
    exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_right hu hv.le)
