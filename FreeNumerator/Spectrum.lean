module

public import FreeNumerator.Center

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


theorem spectrum {ι : Type*} (hq : 0 < q) (S : Finset ι) (g : ι → ZMod q) (f : ι → ℂ) :
    let : NeZero q := ⟨hq.ne'⟩
    ∑ k ∈ range q, ‖∑ i ∈ S, f i * ch q ((k:ZMod q)*g i)‖ ^ 2 =
      q * ∑ z : ZMod q, ‖∑ i ∈ S with g i = z, f i‖ ^ 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    orthogonal_sum (fun i _ => mem_univ (g i)) f]
  simp_rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum]
  rw [sum_comm,sum_filter,mul_sum,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (k : ℕ) :
      f i * ch q ((k:ZMod q)*g i) * conj (f j * ch q ((k:ZMod q)*g j)) =
        (f i * conj (f j)) * ch q ((k:ZMod q)*(g i-g j)) := by
    rw [map_mul,mul_sub,ch_sub]; ring
  simp_rw [he,← mul_sum,orth_range hq]
  simp only [sub_eq_zero]; split <;> ring

theorem spectrum_bound (hq : 0 < q) (hn : 0 ≤ N) (hs : I ⊆ box N)
    (g : ℕ → ZMod q) (hg : ∀ i ∈ I, ∀ j ∈ I, g i = g j → i ≡ j [MOD q]) (β : ℕ → ℂ) :
    ∑ k ∈ range q, ‖∑ i ∈ I, β i * ch q ((k:ZMod q)*g i)‖ ^ 2 ≤
      (q+2*N)*l2 I β ^ 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (z : ZMod q) :
      ‖∑ i ∈ I with g i = z, β i‖^2 ≤
        (1+2*N/q)* ∑ i ∈ I with g i = z, ‖β i‖^2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2)
      (sum_sq_bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact one_class hq (by positivity) (fun _ hi => le_box hn (hs (mem_filter.mp hi).1))
      (fun i hi j hj => hg i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  rw [spectrum hq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => he z))
    (Nat.cast_nonneg q)).trans ?_
  rw [← mul_sum,sum_fiberwise,← mul_assoc,show (q:ℝ)*(1+2*N/q)=q+2*N by field_simp,
    l2_sq]

theorem k_spectrum (hq : 0 < q) (hc : c.Coprime q) (hn : 0 ≤ N) (hi : I ⊆ box N)
    (β : ℕ → ℂ) :
    ∑ k ∈ range q, ‖Ksum β q ((c:ℤ)*k) I‖^2 ≤ (q+2*N)*l2 (box N) β ^ 2 := by
  let g (i : ℕ) := (c:ZMod q)*(i:ZMod q)⁻¹
  let S := I.filter (·.Coprime q)
  have he (k : ℕ) : Ksum β q ((c:ℤ)*k) I =
      ∑ i ∈ S, β i * ch q ((k:ZMod q)*g i) := by
    simp only [Ksum,recPhase,Int.cast_mul,Int.cast_natCast,S,sum_filter,mul_ite,mul_zero,
      g,mul_comm (c:ZMod q) (k:ZMod q),mul_assoc]
  have hs : S ⊆ box N := (filter_subset ..).trans hi
  simp_rw [he]
  refine (spectrum_bound hq hn hs g ?_ β).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l2_nn ..) (l2_sub hs β) _) (by positivity))
  intro i hi j hj hh
  have hi' := unit_nat (mem_filter.mp hi).2; have hj' := unit_nat (mem_filter.mp hj).2
  have hv := (unit_nat hc).mul_left_cancel hh
  apply (natCast_eq_natCast_iff ..).mp
  apply (unit_inv hi').mul_right_cancel
  rw [mul_inv_of_unit _ hi',hv,mul_inv_of_unit _ hj']
