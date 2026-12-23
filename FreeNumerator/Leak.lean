module

public import FreeNumerator.UnitProjection
public import FreeNumerator.Logs

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}


theorem slice {V : Type*} [AddCommMonoid V] (hd : d ∈ q.divisors) (w : ℕ → V) :
    ∑ k ∈ range q with denom q k = d, w k =
      ∑ v ∈ units d, w (liftNum q d v) := by
  symm
  refine sum_bij' (fun v _ => liftNum q d v) (fun k _ => numer q k)
    (fun _ hv => mem_filter.mpr ⟨mem_range.mpr (of_lift hd hv).1,(of_lift hd hv).2.1⟩)
    ?_ (fun _ hv => (of_lift hd hv).2.2) ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk',rfl⟩ := mem_filter.mp hk
    exact num_unit (mem_range.mp hk')
  · intro k hk
    obtain ⟨_,rfl⟩ := mem_filter.mp hk
    exact lift_num (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) _

/-- At a prescribed denominator the multiplier on each square
is at most the conductor divided by the totient of that denominator. -/
theorem one_level [NeZero d] (S : Finset (DC d)) (z : DC d → ℂ) :
    ∑ v ∈ units d, ‖project S z v‖^2 ≤
      ∑ ψ ∈ S, (ψ.conductor:ℝ)/d.totient * ‖z ψ‖^2 := by
  let a (ψ : DC d) := z ψ * (gaussSum ψ stdAddChar / (d.totient:ℂ))
  have he (u : (ZMod d)ˣ) : project S z u.val.val = ∑ ψ ∈ S, a ψ * ψ⁻¹ u.val := by
    exact sum_congr rfl fun ψ _ => by dsimp only [a]; rw [coef_unit,mul_assoc]
  rw [← sum_val_units]
  simp_rw [he]
  refine ((inv_sieve S).transpose (by positivity) a).trans ?_
  rw [mul_sum]
  have ht := Nat.totient_pos.mpr (NeZero.pos d)
  refine sum_le_sum fun ψ _ => ?_
  dsimp only [a]
  rw [norm_mul,norm_div,Complex.norm_natCast,mul_pow,div_pow]
  calc
    _ ≤ (d.totient:ℝ) * (‖z ψ‖^2 * ((√(ψ.conductor:ℝ))^2 / (d.totient:ℝ)^2)) := by
      gcongr; exact gauss_cap _
    _ = _ := by rw [sq_sqrt (by positivity)]; field_simp

theorem transfer_sq [NeZero q] (hd : d ∈ q.divisors) (S : Finset (DC q))
    (z : DC q → ℂ) (hf : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ F) :
    ∑ k ∈ range q with denom q k = d, ‖project S z k‖^2 ≤
      F/d.totient * ∑ χ ∈ S, ‖z χ‖^2 := by
  have hh := Nat.dvd_of_mem_divisors hd
  let : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  let w (ψ : DC d) := z (changeLevel hh ψ)
  rw [slice hd]
  refine le_trans (le_of_eq (sum_congr rfl (fun v hv => congrArg (fun x : ℂ => ‖x‖^2)
    (picked hh S z hv)))) ((one_level (pick hh S) w).trans ?_)
  rw [mul_sum]
  refine sum_le_sum_of_injOn (changeLevel hh) (changeLevel_injective hh).injOn
    (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)) ?_ ?_
  · intro ψ hψ
    have hc := hf _ (mem_filter.mp hψ).2
    rw [conductor_changeLevel] at hc
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) (sq_nonneg _)
  · exact fun χ hχ _ => mul_nonneg (div_nonneg ((Nat.cast_nonneg _).trans (hf χ hχ))
      (by positivity)) (sq_nonneg _)

theorem leak [NeZero q] (S : Finset (DC q)) (z : DC q → ℂ)
    (p : Logs X Z) (hx : (q:ℝ) ≤ 2*X) (hf : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ F)
    (hf' : 0 ≤ F) (hd : 0 < D) {V : Finset ℕ} (hv : V ⊆ highSet D q) :
    ∑ k ∈ V, ‖project S z k‖^2 ≤
      q.divisors.card * (Z^2 * (F/D)) * ∑ χ ∈ S, ‖z χ‖^2 := by
  have h (k : ℕ) (_ : k ∈ V) : denom q k ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨den_dvd ..,NeZero.ne _⟩
  rw [← sum_fiberwise_of_maps_to h,mul_assoc]
  refine sum_pos_bound fun d hd' => ?_
  by_cases hu : D < (d:ℝ)
  · have hn := Nat.pos_of_mem_divisors hd'
    have hb := p.phi hn ((Nat.cast_le.mpr <| Nat.le_of_dvd (NeZero.pos q)
      (Nat.dvd_of_mem_divisors hd')).trans hx)
    have h₀ : F/d.totient ≤ Z^2 * (F/D) := calc
      _ = ((d:ℝ)/d.totient) * (F/d) := by field_simp
      _ ≤ _ := by gcongr
    have hs : V.filter (fun k => denom q k = d) ⊆ (range q).filter (fun k => denom q k = d) :=
      filter_subset_filter _ (hv.trans (filter_subset ..))
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      ((transfer_sq hd' S z hf).trans (mul_le_mul_of_nonneg_right h₀ (by positivity)))
  · have he : V.filter (fun k => denom q k = d) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun k hk => ?_
      obtain ⟨hk',rfl⟩ := mem_filter.mp hk
      exact hu (mem_filter.mp (hv hk')).2
    rw [he,sum_empty]
    positivity
