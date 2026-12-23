module

public import FreeNumerator.TransferCoeff
public import FreeNumerator.Spectrum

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


def project (S : Finset (DC q)) (z : DC q → ℂ) (k : ℕ) :=
  ∑ χ ∈ S, z χ * coef χ k

theorem unit_sieve [NeZero q] (S : Finset (DC q)) :
    SieveBound S univ (fun χ (x : (ZMod q)ˣ) => χ x.val) q.totient := by
  intro z
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    (energy_units z).le

theorem inv_sieve [NeZero q] (S : Finset (DC q)) :
    SieveBound S univ (fun χ (x : (ZMod q)ˣ) => χ⁻¹ x.val) q.totient := by
  intro z
  refine le_trans ?_ (energy_units z).le
  exact sum_le_sum_of_injOn Inv.inv inv_injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

theorem unit_spectrum [NeZero q] (g : (ZMod q)ˣ → ℂ) :
    ∑ k ∈ range q, ‖∑ x : (ZMod q)ˣ, g x * ch q ((k:ZMod q)*x.val)‖^2 =
      q * ∑ x, ‖g x‖^2 := by
  rw [spectrum (NeZero.pos _) univ Units.val]
  congr 1
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro x hx
    have hh : univ.filter (fun u : (ZMod q)ˣ => u.val = x) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u hu => hx ⟨u,(mem_filter.mp hu).2⟩
    simp [hh]
  · intro x
    simp [Units.val_inj,sum_filter]

theorem project_energy [NeZero q] (S : Finset (DC q)) (z : DC q → ℂ) :
    ∑ k ∈ range q, ‖project S z k‖^2 ≤
      (q:ℝ)/q.totient * ∑ χ ∈ S, ‖z χ‖^2 := by
  let G (x : (ZMod q)ˣ) := ∑ χ ∈ S, z χ * χ x.val
  have he (k : ℕ) : project S z k =
      (∑ x : (ZMod q)ˣ, G x * ch q ((k:ZMod q)*x.val))/(q.totient:ℂ) := by
    simp only [project,coef_units,← mul_div_assoc,← sum_div,mul_sum,G,sum_mul,mul_assoc]
    rw [sum_comm]
  have hg : ∑ x, ‖G x‖^2 ≤ (q.totient:ℝ) * ∑ χ ∈ S, ‖z χ‖^2 :=
    (unit_sieve S).transpose (by positivity) z
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  simp_rw [he,norm_div,Complex.norm_natCast,div_pow,← sum_div,unit_spectrum G]
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (Nat.cast_nonneg q)) (sq_nonneg _)) (le_of_eq (by field_simp))

def pick (hd : d ∣ q) (S : Finset (DC q)) :=
  univ.filter fun ψ : DC d => changeLevel hd ψ ∈ S

theorem picked [NeZero q] (hd : d ∣ q) (S : Finset (DC q)) (z : DC q → ℂ)
    (hv : v ∈ units d) :
    project S z (liftNum q d v) = project (pick hd S) (fun ψ => z (changeLevel hd ψ)) v := by
  have hh : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd,NeZero.ne _⟩
  let : NeZero d := ⟨(Nat.pos_of_mem_divisors hh).ne'⟩
  let U := S.filter fun χ => χ.conductor ∣ d
  have he : project U z (liftNum q d v) = project S z (liftNum q d v) := by
    refine sum_subset (filter_subset ..) fun χ hχ hu => mul_eq_zero_of_right _ ?_
    by_contra hn
    have hs := support hn
    rw [(of_lift hh hv).2.1] at hs
    exact hu (mem_filter.mpr ⟨hχ,hs⟩)
  rw [← he]
  symm
  refine sum_bij (fun ψ _ => changeLevel hd ψ) ?_
    (fun _ _ _ _ h => changeLevel_injective hd h) ?_ ?_
  · intro ψ hψ
    exact mem_filter.mpr ⟨(mem_filter.mp hψ).2,
      (mem_conductorSet_iff_conductor_dvd _ hd).mp (changeLevel_factorsThrough ψ hd)⟩
  · intro χ hχ
    obtain ⟨hχ,hc⟩ := mem_filter.mp hχ
    have h : χ.FactorsThrough d := (mem_conductorSet_iff_conductor_dvd _ hd).mpr hc
    exact ⟨h.χ₀,mem_filter.mpr ⟨mem_univ _,h.eq_changeLevel ▸ hχ⟩,h.eq_changeLevel.symm⟩
  · exact fun ψ _ => by rw [coef_down hd]
