module

public import FreeNumerator.Square

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


lemma symmetric_product {ι κ : Type*} (S : Finset ι) (f : ι → ℝ) (g : ι → κ)
    [DecidableEq κ] (h : ∀ i ∈ S, ((S.filter fun j => g i = g j).card : ℝ) ≤ L) :
    ∑ i ∈ S, ∑ j ∈ S with g i = g j, f i * f j ≤ L * ∑ i ∈ S, (f i)^2 := by
  have hh : ∑ i ∈ S, ∑ j ∈ S with g i = g j, (f i)^2 ≤ L * ∑ i ∈ S, (f i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have he : ∑ i ∈ S, ∑ j ∈ S with g i = g j, (f j)^2 =
      ∑ i ∈ S, ∑ j ∈ S with g i = g j, (f i)^2 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [eq_comm (a := g j)]
  have he' : ∑ i ∈ S, ∑ j ∈ S with g i = g j, 2 * (f i * f j) ≤
      ∑ i ∈ S, ∑ j ∈ S with g i = g j, ((f i)^2 + (f j)^2) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (f i-f j)]
  simp only [← mul_sum _ _ (2:ℝ),sum_add_distrib,he] at he'
  linarith

theorem corr_bound (h : Stage d P X Q N H U R) (hs : s ∈ box Q) (ht : t ∈ box Q)
    {K : ℝ} (hc : (((box N).filter (meetAt s u t v)).card:ℝ) ≤ K) :
    ‖corr d N H s u t v‖ ≤ K * (2*H)^2 := by
  rw [sq]
  refine (norm_sum_le ..).trans ((sum_pos_bound ?_).trans
    (mul_le_mul_of_nonneg_right hc (mul_self_nonneg _)))
  intro n hn
  have := h.hp
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (h.block.waves h.amp.hu.1 hs _) (h.block.waves h.amp.hu.1 ht _)
    (norm_nonneg _) (by positivity)

theorem product_size (h : Stage d P X Q N H U R) (hs : s ∈ box Q) (hu : u ∈ P) :
    ((s*u:ℕ):ℝ) ≤ X^8 := by
  have hx : 1 ≤ X := by linarith [h.xp]
  rw [Nat.cast_mul]
  exact (mul_le_mul ((le_box h.qp.le hs).trans h.qx) ((h.amp.small _ hu).trans h.ux)
    (by positivity) (zero_le_one.trans hx)).trans <|
      by rw [← sq]; exact pow_le_pow_right₀ hx (by decide)

theorem prod_card (h : Stage d P X Q N H U R) (hL : Scale (X^8) L) (i : Pair) (hi : i ∈ idx Q P) :
    (((idx Q P).filter (fun j => prod i = prod j)).card:ℝ) ≤ L := by
  obtain ⟨hs,hu⟩ := mem_product.mp hi
  refine count_inj Prod.snd ?_ ?_ (hL.divisors (product_size h hs hu))
  · intro j hj
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans (mem_filter.mp hj).2.symm.dvd,
      (Nat.mul_pos (pos_box hs) (h.prime hu)).ne'⟩
  · intro j hj k hk he
    have hh := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
    unfold prod at hh
    rw [he] at hh
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right
      (h.prime (mem_product.mp (mem_filter.mp hk).1).2) hh) he

theorem diagonal (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) :
    ‖diag P Q N H d lam‖ ≤ L^2*N*Q*U*H^2 := by
  let f (i : Pair) := ‖lam i.1‖
  have hu := h.up; have hl := hL.pos; have hn := h.np; have hq := h.qp
  have hc : ∑ i ∈ idx Q P, (f i)^2 ≤ 64*U * Q := by
    simp only [idx,f,sum_product,sum_const,nsmul_eq_mul,← mul_sum]
    exact mul_le_mul h.card hw (by positivity) (by positivity)
  have hp := (symmetric_product _ f prod (prod_card h hL)).trans
    (mul_le_mul_of_nonneg_left hc hl.le)
  refine (norm_sum_le ..).trans <| le_trans ?_
    ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*N*(2*H)^2)).trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun i hi => (norm_sum_le ..).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [weighted,norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left
      (corr_bound h (mem_product.mp hi).1 (mem_product.mp (mem_filter.mp hj).1).1
        ((Nat.cast_le.mpr <| card_filter_le ..).trans (card_box hn.le))) (by positivity)
  · calc
      _ = L * 512 * N * Q * U * H^2 := by ring
      _ ≤ L * L * N * Q * U * H^2 := by
        have := (by norm_num : (512:ℝ) ≤ 2^20).trans hL.large
        gcongr
      _ = _ := by ring
