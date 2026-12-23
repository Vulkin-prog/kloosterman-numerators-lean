module

public import FreeNumerator.FourierNorm
public import FreeNumerator.Conductors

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


def lin (w α : ℕ → ℂ) (M : ℝ) :=
  ∑ m ∈ box M, w m * α m

def pol (w : ℕ → ℕ → ℂ) (M : ℝ) (q : ℕ) (ξ : ℝ) :=
  lin (w q) (fun m => phase (m*ξ)) M

theorem to_test (w : ℕ → ℕ → ℂ) (ha : FourierTest M A α) (q : ℕ) :
    ‖lin (w q) α M‖ ≤ A*envelope (fun _ _ => True) (pol w M) q := by
  apply ha _ _ (envelope_nn ..)
  intro ξ
  refine le_csSup ?_ ⟨ξ,True.intro,rfl⟩
  refine ⟨∑ m ∈ box M, ‖w q m‖,?_⟩
  rintro _ ⟨t,_,rfl⟩
  unfold pol lin
  refine (norm_sum_le ..).trans (sum_le_sum fun _ _ => ?_)
  rw [norm_mul,phase_norm,mul_one]

theorem test_rms (hq : 0 < Q) (w : ℕ → ℕ → ℂ) (a : ℕ → ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∀ q ∈ box Q, FourierTest M A (a q)) (hB : 0 ≤ B)
    (h : ∀ ξ : ℕ → ℝ, rms Q (fun q => pol w M q (ξ q)) ≤ B) :
    rms Q (fun q => lin (w q) (a q) M) ≤ A*B := by
  let e := envelope (fun _ _ => True) (pol w M)
  have he : measureQ Q e ≤ B :=
    measureQ_envelope hq hB (fun _ => ⟨0,True.intro⟩) (fun ξ _ => h ξ)
  have hg (q : ℕ) : ‖(e q:ℂ)‖ = e q := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (envelope_nn ..)]
  refine (rms_point Q _ (fun q => (e q:ℂ)) hA ?_).trans
    (mul_le_mul_of_nonneg_left ?_ hA)
  · intro q hq'; rw [hg]; exact to_test w (ha _ hq') q
  · rw [← measureQ_rms hq.le]; simp_rw [hg]; exact he

def linearWeight (z : Data) (u : Region) (D : ℝ) (q m : ℕ) :=
  ∑ n ∈ u.I q, if m ∈ front (u.J q) (u.h q n) then
    z.β n * upper D q (z.c q) m n else 0

def phaseH (z : Data) (u : Region) (D : ℝ) (q : ℕ) (ξ : ℝ) :=
  domain z.β (u.I q) (u.J q) (u.h q) (pureUpper D ξ q (z.c q))

theorem linearize (hj : Segment M (u.J q)) (z : Data) (D : ℝ) (α : ℕ → ℂ) :
    lin (linearWeight z u D q) α M =
      domain z.β (u.I q) (u.J q) (u.h q) (fun m n => α m * upper D q (z.c q) m n) := by
  simp only [lin,linearWeight,sum_mul,ite_mul,zero_mul,domain,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hj.front _).sub]
  exact sum_congr rfl fun _ _ => by ring

/-- Only the estimate for the large additive denominators pays the Fourier norm. -/
theorem weighted (hq : 0 < Q) (hu : u.Ok M N Q) (hA : 0 ≤ A)
    (ha : ∀ q ∈ box Q, FourierTest M A (z.α q)) (hB : 0 ≤ B)
    (h : ∀ ξ : ℕ → ℝ, rms Q (fun q => phaseH z u D q (ξ q)) ≤ B) :
    rms Q (Hsum z u D) ≤ A*B := by
  rw [rms_congr (f := Hsum z u D) (fun q hq' => (linearize (hu.second q hq') z D (z.α q)).symm :
    ∀ q ∈ box Q, Hsum z u D q = lin (linearWeight z u D q) (z.α q) M)]
  apply test_rms hq _ _ hA ha hB
  intro ξ
  exact le_trans (rms_congr (f := fun q => pol (linearWeight z u D) M q (ξ q))
    (g := fun q => phaseH z u D q (ξ q)) (fun q hq' =>
    linearize (hu.second q hq') z D (fun m => phase (m*ξ q)))).le (h ξ)
