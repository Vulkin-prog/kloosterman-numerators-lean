module

public import FreeNumerator.Atoms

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



open MeasureTheory AddCircle

lemma good_grid (hq : 0 < q) {G : Torus → ℝ} (hc : Continuous G) :
    ∃ t : ℝ, (∑ k ∈ range q, G ((t+(k:ℝ)/q:ℝ):Torus)) / q ≤
      ∫ x, G x ∂haarAddCircle := by
  let H (k : ℕ) (x : Torus) := G (x + (((k:ℝ)/q:ℝ):Torus))
  let L (x : Torus) := ∑ k ∈ range q, H k x
  have hh (k : ℕ) : Continuous (H k) := hc.comp (continuous_id.add continuous_const)
  have hl : Continuous L := continuous_finsetSum _ (fun k _ => hh k)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hl.continuousOn
  have hm : L x ≤ ∫ y, L y ∂haarAddCircle := by
    have hu := integral_mono (μ := haarAddCircle) (integrable_const (L x))
      (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => hx (Set.mem_univ y))
    simpa using hu
  have he : (∫ y, L y ∂haarAddCircle) = q * ∫ y, G y ∂haarAddCircle := by
    have hi (k : ℕ) (_ : k ∈ range q) : Integrable (H k) haarAddCircle :=
      (hh k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold L
    rw [integral_finsetSum _ hi]
    simp [H,integral_add_right_eq_self G]
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm,← he]
  simpa only [L,H,QuotientAddGroup.mk_add] using hm

def density (M : ℝ) (α : ℕ → ℂ) (x : Torus) :=
  ∑ n ∈ box M, α n * conj (character n x)

theorem density_continuous (M : ℝ) (α : ℕ → ℂ) : Continuous (density M α) := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
  exact Complex.continuous_conj.comp (AddCircle.fourier (n:ℤ)).continuous

lemma shifted_grid (hq : 0 < q) (hm : m < q) (hn : n < q) (t : ℝ) :
    (∑ k ∈ range q, conj (character n ((t+(k:ℝ)/q:ℝ):Torus)) *
      phase (m*(t+(k:ℝ)/q))) = if m = n then (q:ℂ) else 0 := by
  have ht (k : ℕ) : conj (character n ((t+(k:ℝ)/q:ℝ):Torus)) * phase (m*(t+(k:ℝ)/q)) =
      (conj (phase (n*t))*phase (m*t))*(conj (ray q k n)*ch q ((k:ZMod q)*m)) := by
    rw [character_coe,mul_add,mul_add,phase_add,phase_add,map_mul,← ray_ch hq]
    unfold ray; ring
  have eq : (m:ZMod q) = n ↔ m = n :=
    ⟨fun h => ((natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt hm hn,by rintro rfl; rfl⟩
  simp only [ht,← mul_sum,orth_ray hq,eq]
  split
  · subst m; simp [Complex.conj_mul',phase_norm]
  · exact mul_zero _

theorem interpolate (hq : ⌊2*M⌋₊ < q) (t : ℝ) (α : ℕ → ℂ) (hm : m ∈ box M) :
    α m = ∑ k ∈ range q, density M α ((t+(k:ℝ)/q:ℝ):Torus) / q *
      phase (m*(t+(k:ℝ)/q)) := by
  have hp := (Nat.zero_le _).trans_lt hq
  have he (n : ℕ) (hn : n ∈ box M) := shifted_grid hp ((mem_Ioc.mp hm).2.trans_lt hq)
    ((mem_Ioc.mp hn).2.trans_lt hq) t
  simp only [div_mul_eq_mul_div,← sum_div,density,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hid := sum_congr (s₁ := box M) rfl (fun n hn => congrArg (α n * ·) (he n hn))
  rw [hid]
  simp [mul_ite,hm,show (q:ℂ) ≠ 0 by positivity]

/-- An atomic representing measure whose variation is bounded by the
continuous Fourier inversion cost. No density approximation is needed. -/
theorem fourier_l1 (M : ℝ) (α : ℕ → ℂ) :
    FourierNorm M (∫ x, ‖density M α x‖ ∂haarAddCircle) α := by
  let q := ⌊2*M⌋₊+1
  obtain ⟨t,ht⟩ := good_grid (Nat.succ_pos ⌊2*M⌋₊) (density_continuous M α).norm
  refine atoms (range q) (fun k => density M α ((t+(k:ℝ)/q:ℝ):Torus) / (q:ℂ))
    (fun k => t+(k:ℝ)/q) ?_ (fun _ hm => interpolate (Nat.lt_succ_self _) t α hm)
  simp only [norm_div,Complex.norm_natCast,← sum_div]
  exact ht

