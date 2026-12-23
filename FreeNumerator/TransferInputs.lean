module

public import FreeNumerator.TransferSplit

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


variable {S V : Finset ℕ}

theorem broad_A (hq : 0 < q) (hm : 0 ≤ M) (hj : J ⊆ box M) (hv : V ⊆ range q)
    (α : ℕ → ℂ) :
    ∑ k ∈ V, ‖Ahat α J q k‖^2 ≤ (q+2*M)*l2 J α^2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)) ?_
  have he (m k : ℕ) : conj (ray q k m) = ch q ((k:ZMod q)* -(m:ZMod q)) := by
    rw [mul_neg,ch_neg,ray_ch hq]
  simp only [Ahat,he]
  exact spectrum_bound hq hm hj (fun m => -(m:ZMod q))
    (fun _ _ _ _ h => (natCast_eq_natCast_iff ..).mp (neg_injective h)) α

theorem narrow_A (hm : 1 ≤ M) (hj : J ⊆ box M) (hu : 0 ≤ U) (hu' : U^2 ≤ M)
    (hv : V ⊆ lowSet U q) (α : ℕ → ℂ) :
    ∑ k ∈ V, ‖Ahat α J q k‖^2 ≤ 72*M*l2 J α^2 := by
  let γ := masked (fun m => conj (α m)) J
  have he (d : ℕ) (hd : d ∈ q.divisors) (v : ℕ) :
      ‖Ahat α J q (liftNum q d v)‖ = ‖Additive.Z γ M ((v:ℝ)/d)‖ := by
    have hh := Nat.dvd_of_mem_divisors hd
    have hq := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have ht := Nat.pos_of_mem_divisors hd
    have hz : (liftNum q d v:ℝ)/q = (v:ℝ)/d := by
      rw [liftNum,Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity),mul_right_comm,
        ← Nat.cast_mul,Nat.div_mul_cancel hh,mul_comm]
    rw [← Complex.norm_conj,Ahat,Additive.Z]
    unfold γ
    rw [mask_eq _ (fun n => phase (n*((v:ℝ)/d))) hj]
    simp only [map_sum,map_mul,Complex.conj_conj,ray,hz]
  have hs : ∀ k ∈ V, denom q k ∈ q.divisors.filter (fun d : ℕ => (d:ℝ) ≤ U) :=
    fun k hk => mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨den_dvd ..,by
      have := mem_range.mp (mem_filter.mp (hv hk)).1; omega⟩,(mem_filter.mp (hv hk)).2⟩
  have hb : ∑ k ∈ V, ‖Ahat α J q k‖^2 ≤ ∑ d ∈ upto (2*U), Additive.energy γ M d := by
    rw [← sum_fiberwise_of_maps_to hs]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Additive.energy_nn ..))
    · intro d hd
      have hs' := filter_subset_filter (fun k => denom q k = d) (hv.trans (filter_subset ..))
      refine le_trans (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)) ?_
      rw [slice (mem_filter.mp hd).1,Additive.energy]
      exact le_of_eq (sum_congr rfl fun v _ => by rw [he d (mem_filter.mp hd).1])
    · intro d hd
      obtain ⟨hd,hb⟩ := mem_filter.mp hd
      exact (mem_upto (by positivity)).mpr ⟨Nat.pos_of_mem_divisors hd,by linarith⟩
  have hv' : l2 (box M) γ ^ 2 = l2 J α ^ 2 := by
    unfold γ; rw [mask_l2 _ hj,l2_sq]; simp only [Complex.norm_conj]
  refine hb.trans ((Additive.large_sieve hu (by linarith) γ).trans ?_)
  rw [hv']
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem Bhat_norm (hc : c.Coprime q) (χ : DC q) (β : ℕ → ℂ) (I : Finset ℕ) :
    ‖Bhat β I c χ‖ = ‖twistI β I χ‖ := by
  rw [Bhat,norm_mul,Complex.norm_conj,show ‖χ c‖ = 1 from χ.unit_norm_eq_one
    (unit_nat hc).unit,one_mul]

theorem broad_B (p : Logs X Z) (hq : 0 < q) (hx : (q:ℝ) ≤ 2*X) (hc : c.Coprime q)
    (hv : V ⊆ range q) (β : ℕ → ℂ) (I S : Finset ℕ) :
    ∑ k ∈ V, ‖project (pool S q) (Bhat β I c) k‖^2 ≤ Z^2 * chare S β I q := by
  let : NeZero q := ⟨hq.ne'⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _))
    ((project_energy ..).trans ?_)
  simp_rw [Bhat_norm hc]
  exact mul_le_mul_of_nonneg_right (p.phi hq hx) (chare_nn ..)

theorem narrow_B (p : Logs X Z) (hq : 0 < q) (hx : (q:ℝ) ≤ 2*X) (hc : c.Coprime q)
    (hv : V ⊆ highSet D q) (hd : 0 < D) (hf : 0 ≤ F) (ht : S ⊆ upto F)
    (hi : I ⊆ box N) (hn : 1 ≤ N) (hfn : F^2 ≤ N) (β : ℕ → ℂ) :
    ∑ k ∈ V, ‖project (pool S q) (Bhat β I c) k‖^2 ≤
      q.divisors.card * (Z^2 * (F/D)) * (72*N*l2 I β^2) := by
  let : NeZero q := ⟨hq.ne'⟩
  have ht' : S ⊆ upto (2*F) := fun _ h => (mem_upto (by positivity)).mpr
    ⟨upto_pos (ht h),((mem_upto hf).mp (ht h)).2.trans (by linarith)⟩
  refine (leak (pool S q) _ p hx (fun χ hχ => ((mem_upto hf).mp (ht (mem_pool.mp hχ))).2)
    hf hd hv).trans ?_
  simp_rw [Bhat_norm hc]
  exact mul_le_mul_of_nonneg_left ((pointwise hq hi hf (by linarith) ht' β).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity)
