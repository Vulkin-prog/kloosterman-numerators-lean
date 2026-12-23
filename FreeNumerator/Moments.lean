module

public import FreeNumerator.Allocation

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open PrimeVariance

/-- Finite orthogonality identity with a possibly non-surjective frequency map. -/
theorem orthogonal_sum {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {g : ι → κ} (hg : ∀ i ∈ s, g i ∈ t) (f : ι → ℂ) :
    ((∑ j ∈ t, ‖∑ i ∈ s with g i = j, f i‖ ^ 2 : ℝ) : ℂ) =
    ∑ p ∈ s ×ˢ s with g p.1 = g p.2, f p.1 * conj (f p.2) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]
  have eq (j : κ) : ∑ i ∈ s with g i = j, ∑ k ∈ s with g k = j, f i * conj (f k) =
      ∑ i ∈ s with g i = j, ∑ k ∈ s with g i = g k, f i * conj (f k) := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
    simp only [eq_comm (a := j)]
  simp_rw [eq]
  rw [sum_fiberwise_of_maps_to hg,sum_filter,sum_product]
  simp only [sum_filter]

def poly (S : Finset Tr) (f : Tr → ℂ) (x : ℝ) :=
  ∑ t ∈ S, f t * phase (t.r * x)

def pitch (p : Tr × Tr) := p.1.r + p.2.r
def fourier2 (S : Finset Tr) (f : Tr → ℂ) (j : ℤ) :=
  ∑ p ∈ S ×ˢ S with pitch p = j, f p.1 * f p.2

/-- The fourth moment, in the Parseval normalization for the circle of mass one. -/
def moment (S : Finset Tr) (f : Tr → ℂ) (R : ℝ) :=
  ∑ j ∈ band (2*R), ‖fourier2 S f j‖^2

theorem moment_nn (S : Finset Tr) (f : Tr → ℂ) (R : ℝ) : 0 ≤ moment S f R :=
  sum_nonneg fun _ _ => sq_nonneg _

namespace Window
variable {S : Finset Tr} {U H R : ℝ} (h : Window S U H R)
include h

theorem pitch_mem (p : Tr × Tr) (hp : p ∈ S ×ˢ S) : pitch p ∈ band (2*R) := by
  have := h.rpos
  rw [band_iff (by positivity),pitch,Int.cast_add,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h.rad _ (mem_product.mp hp).1)
    (h.rad _ (mem_product.mp hp).2))

theorem square (f : Tr → ℂ) (x : ℝ) :
    (poly S f x)^2 = ∑ j ∈ band (2*R), fourier2 S f j * phase (j*x) := by
  rw [poly,sq,sum_mul_sum]
  symm
  have eq (j : ℤ) : fourier2 S f j * phase (j*x) =
      ∑ p ∈ S ×ˢ S with pitch p = j, (f p.1 * phase (p.1.r*x)) *
        (f p.2 * phase (p.2.r*x)) := by
    rw [fourier2,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.mp hp).2,pitch,Int.cast_add,add_mul,phase_add]
    ring
  simp_rw [eq]
  rw [sum_fiberwise_of_maps_to h.pitch_mem,sum_product]

theorem expand (f : Tr → ℂ) :
    (moment S f R : ℂ) = ∑ z ∈ lists S, fourth f z := by
  unfold lists
  rw [show (quads S).filter collides =
      ((S ×ˢ S) ×ˢ S ×ˢ S).filter (fun z => pitch z.1 = pitch z.2) by
        congr 1]
  exact orthogonal_sum h.pitch_mem (fun p => f p.1 * f p.2)

theorem one_row {a : ℕ} (r : Row a) (B : ℝ) :
    ∑ b ∈ box B, moment S (r.entry b) R ≤ ∑ z ∈ lists S, ‖r.bsum B z‖ := by
  have he : ((∑ b ∈ box B, moment S (r.entry b) R : ℝ) : ℂ) =
      ∑ z ∈ lists S, r.bsum B z := by
    rw [Complex.ofReal_sum]
    simp_rw [h.expand]
    exact sum_comm
  have hn := norm_sum_le (lists S) (r.bsum B)
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg fun _ _ => moment_nn ..)] at hn
  exact hn
