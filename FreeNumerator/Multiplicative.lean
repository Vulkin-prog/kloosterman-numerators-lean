module

public import FreeNumerator.FactorSums
public import FreeNumerator.Separate
public import PrimeVariance.Conductors
public import PrimeVariance.Gauss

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


def twistI (β : ℕ → ℂ) (I : Finset ℕ) (χ : DC q) : ℂ :=
  ∑ n ∈ I, β n * χ n

def primitiveSq (β : ℕ → ℂ) (I : Finset ℕ) (q : ℕ) :=
  ∑ χ ∈ primitive q, ‖twistI β I χ‖^2

lemma prim_nn (β : ℕ → ℂ) (I : Finset ℕ) (q : ℕ) : 0 ≤ primitiveSq β I q :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Bessel's inequality at one level, including the exact sieve weight. -/
theorem bessel (hq : 0 < q) (N : ℝ) (β : ℕ → ℂ) :
    (q:ℝ)/q.totient * primitiveSq β (box N) q ≤ Additive.energy β N q := by
  let : NeZero q := ⟨hq.ne'⟩
  let t := Additive.signed (box N)
  let z (m : ℤ) := β m.toNat
  have ht := Nat.totient_pos.mpr hq
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),primitiveSq,mul_sum]
  calc
    _ ≤ ∑ ψ : DC q, ‖∑ a : (ZMod q)ˣ, additiveSum t z a * ψ a.val‖^2 := by
      refine sum_le_sum_of_injOn Inv.inv inv_injective.injOn (subset_univ _) ?_
        (fun _ _ _ => sq_nonneg _)
      intro χ hχ
      simpa only [t,z,twistI,Additive.sum_signed,Int.toNat_natCast,Int.cast_natCast] using
        (primitive_transfer χ ((mem_primitive χ).mp hχ) t z).le
    _ = _ := by
      rw [energy_units,mul_comm,Additive.energy,← sum_val_units]
      simp only [additiveSum,t,z,Additive.sum_signed,Int.toNat_natCast,Int.cast_natCast,Additive.Z]

theorem mls (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (β : ℕ → ℂ) :
    ∑ d ∈ upto (2*R), (d:ℝ)/d.totient * primitiveSq β (box N) d ≤
      (56*N+16*R^2)*l2 (box N) β^2 :=
  (sum_le_sum fun _ hd => bessel (upto_pos hd) N β).trans (Additive.large_sieve hr hn β)

theorem weaker {J : Finset ℕ} (hj : J ⊆ upto (2*R))
    (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (β : ℕ → ℂ) :
    ∑ d ∈ J, primitiveSq β (box N) d ≤
      (56*N+16*R^2)*l2 (box N) β^2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => prim_nn ..))
    ((sum_le_sum ?_).trans (mls hr hn β))
  intro d hd
  have hd' := Nat.totient_pos.mpr (upto_pos hd)
  exact le_mul_of_one_le_left (prim_nn ..) ((one_le_div (by positivity)).mpr
    (by exact_mod_cast Nat.totient_le d))

theorem lifted (hd : d ∣ q) (ψ : DC d) (n : ℕ) :
    changeLevel hd ψ n = if n.Coprime q then ψ n else 0 := by
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    exact_mod_cast changeLevel_eq_cast_of_dvd' ψ hd (a := (n:ℤ))
      (by simpa using Nat.isCoprime_iff_coprime.mpr hn)
  · rw [ite_eq_right hn]
    exact MulChar.map_nonunit _ (fun h => hn ((isUnit_iff_coprime ..).mp h))

theorem lift_sum (hd : d ∣ q) (ψ : DC d) (β : ℕ → ℂ) (I : Finset ℕ) :
    twistI β I (changeLevel hd ψ) = ∑ n ∈ I with n.Coprime q, β n * ψ n := by
  simp only [twistI,lifted,sum_filter,mul_ite,mul_zero]

def pool (T : Finset ℕ) (q : ℕ) := univ.filter (fun χ : DC q => χ.conductor ∈ T)
def chare (T : Finset ℕ) (β : ℕ → ℂ) (I : Finset ℕ) (q : ℕ) :=
  ∑ χ ∈ pool T q, ‖twistI β I χ‖^2

@[simp] theorem mem_pool {T : Finset ℕ} : χ ∈ pool T q ↔ χ.conductor ∈ T := by simp [pool]

lemma chare_nn (T : Finset ℕ) (β : ℕ → ℂ) (I : Finset ℕ) (q : ℕ) :
    0 ≤ chare T β I q := sum_nonneg fun _ _ => sq_nonneg _

theorem charges {T : Finset ℕ} (w : DC q → ℝ) :
    ∑ χ ∈ pool T q, w χ =
    ∑ f ∈ T with f ∣ q, ∑ χ : DC q with χ.conductor = f, w χ := by
  have hm (χ : DC q) (hχ : χ ∈ pool T q) : χ.conductor ∈ T.filter (· ∣ q) :=
    mem_filter.mpr ⟨mem_pool.mp hχ,χ.conductor_dvd_level⟩
  rw [← sum_fiberwise_of_maps_to hm w]
  refine sum_congr rfl fun f hf => sum_congr ?_ fun _ _ => rfl
  ext χ
  simp only [mem_filter,mem_pool,mem_univ,true_and]
  exact ⟨And.right,fun he => ⟨he.symm ▸ (mem_filter.mp hf).1,he⟩⟩

/-- At fixed modulus clip the input once, not once per divisor. -/
theorem pointwise {T : Finset ℕ} (hq : 0 < q) (hi : I ⊆ box N)
    (hr : 0 ≤ R) (hn : 1 ≤ 2*N) (ht : T ⊆ upto (2*R)) (β : ℕ → ℂ) :
    chare T β I q ≤ (56*N+16*R^2)*l2 I β^2 := by
  let : NeZero q := ⟨hq.ne'⟩
  let V := I.filter (Nat.Coprime · q)
  have hv : V ⊆ I := filter_subset ..
  have he : chare T β I q =
      ∑ f ∈ T with f ∣ q, primitiveSq (masked β V) (box N) f := by
    rw [chare,charges]
    refine sum_congr rfl fun f hf => ?_
    rw [sum_conductor (mem_filter.mp hf).2,primitiveSq]
    refine sum_congr rfl fun ψ _ => ?_
    rw [lift_sum,twistI,mask_eq β (fun n => ψ n) (hv.trans hi)]
  rw [he]
  refine (weaker ((filter_subset ..).trans ht) hr hn _).trans ?_
  rw [mask_l2 β (hv.trans hi),l2_sq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hv
    (fun _ _ _ => sq_nonneg _)) (by nlinarith [sq_nonneg R])
