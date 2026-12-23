module

public import FreeNumerator.MeshNorm
public import FreeNumerator.Supremum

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


open Mesh

theorem Room.moving_rms (hr : Room M N Q R) (hx : 16 ≤ M*N)
    (hL : Scale (((M*N)^2)^80) L) (hg : Mesh.Good M N Q z hs) (hb : l2 (box N) β ≤ √N) :
    rms Q (moving M (cutoff (M*N)) β z hs) ≤ L^25 * (M*N)/boundaryGain R := by
  let D := cutoff (M*N)
  let A := outlay L M N R
  let b := corrected M D β (fun q => baseTrial M (z q) (hs q))
  let t := layerAt M D β z hs
  have h := (hr.frame le_rfl (by linarith) hL)
  have he := (boundary_range hr.r).2
  have hrx : boundaryGain R ≤ (M*N)^2 := he.trans
    ((le_self_pow₀ hr.r (by decide : (2:ℕ) ≠ 0)).trans (hr.gainM.trans
      ((le_mul_of_one_le_right hr.mp.le hr.n).trans (le_self_pow₀ hr.xone (by decide)))))
  obtain ⟨i,hi,hu,hv⟩ := exists_level (boundary_range hr.r).1 hrx
  have hb' : (i:ℝ) ≤ L^2 := by
    refine le_trans (Nat.cast_le.mpr ?_) (level_card h.low h.low.xpos.le le_rfl)
    rw [levels,card_range]
    exact le_trans (Nat.le_succ _) (mem_range.mp hi).le
  have hl := hL.pos; have hp := hr.xp; have hG := boundary_pos hr.rp
  have ha : 0 ≤ A := by unfold A outlay; positivity
  have hm : rms Q (moving M D β z hs) =
      rms Q (fun q => (b q + ∑ l ∈ range i, t l q) + fringeAt M D β z hs i q) :=
    rms_congr fun q hq => split_domain hr.mp.le (hg.ok q hq).second ..
  have ht : rms Q (fun q => ∑ l ∈ range i, t l q) ≤ L^2 * A := by
    refine (rms_sum Q (range i) t).trans ((sum_pos_bound (X := A) ?_).trans ?_)
    · exact fun l hl => layer_rms hr hx hL hg hb
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (mem_range.mp hl).le).trans hu)
    · rw [card_range]; exact mul_le_mul_of_nonneg_right hb' ha
  change rms Q (moving M D β z hs) ≤ _
  rw [hm]
  refine (rms_add ..).trans ((add_le_add ((rms_add ..).trans
    (add_le_add (base_rms hr hx hL hg hb) ht)) (fringe_rms hr hx hL hg hb hu hv.le)).trans ?_)
  have hv' : 1+L^2+(1+1) ≤ L^3 := by
    have hh : 4 ≤ L := hL.extra (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg L)]
  exact le_trans (le_of_eq (by ring : A+L^2*A+(A+A) = (1+L^2+(1+1))*A))
    ((mul_le_mul_of_nonneg_right hv' ha).trans_eq (by unfold A outlay; ring))

def movingMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × (ℕ → ℝ)) => u.1.Ok M N q ∧ Steady u.2)
    fun q u => domain β u.1.I u.1.J u.2 (residual M (cutoff (M*N)) u.1.ξ q u.1.c)

def productMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × ℝ) => u.1.Ok M N q ∧ 0 ≤ u.2)
    fun q u => product β u.1.I u.1.J u.2 (residual M (cutoff (M*N)) u.1.ξ q u.1.c)

def balancedMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (w : Trial) => w.Ok M N q)
    fun q w => rectangle β w.I w.J (fun m n => delta q w.c (m*n))

def balancedProductMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × ℝ) => u.1.Ok M N q ∧ 0 ≤ u.2)
    fun q u => product β u.1.I u.1.J u.2 (fun m n => delta q u.1.c (m*n))

theorem Room.moving_max (hr : Room M N Q R) (hx : 16 ≤ M*N)
    (hL : Scale (((M*N)^2)^80) L) (hb : l2 (box N) β ≤ √N) :
    measureQ Q (movingMax M N β) ≤ L^25 * (M*N)/boundaryGain R := by
  have hh := hr.xp; have hG := boundary_pos hr.rp; have hl := hL.pos
  refine measureQ_envelope hr.qp (by positivity)
    (fun q => ⟨(plainTrial,fun _ => 0),plain_ok ..,steady_constant _⟩) ?_
  exact fun z hz => hr.moving_rms hx hL (z := fun q => (z q).1) (hs := fun q => (z q).2)
    ⟨fun q hq => (hz q hq).1,fun q hq => (hz q hq).2⟩ hb

theorem Room.plain_max (hr : Room M N Q R) (hx : 16 ≤ M*N)
    (hL : Scale (((M*N)^2)^80) L) (hb : l2 (box N) β ≤ √N) :
    measureQ Q (twistedMax M N β) ≤ L^19 * (M*N)/R := by
  have hh := hr.xp; have hG := hr.rp; have hl := hL.pos
  exact measureQ_envelope hr.qp (by positivity) (fun q => ⟨plainTrial,plain_ok ..⟩)
    (fun _ hz => hr.rectangles (by linarith) hL hz hb)
