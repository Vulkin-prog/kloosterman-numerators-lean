module

public import FreeNumerator.Slice

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Off Real

def weighted (d : Block) (N H : ℝ) (lam : ℕ → ℂ) (s u t v : ℕ) :=
  lam s * conj (lam t) * corr d N H s u t v

def regular (P : Finset ℕ) (N H : ℝ) (d : Block) (lam : ℕ → ℂ) (s t : ℕ) :=
  ∑ u ∈ P, ∑ v ∈ P, if Good s u t v then weighted d N H lam s u t v else 0

def offSum (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :=
  ∑ s ∈ box Q, ∑ t ∈ box Q, regular P N H d lam s t

variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block} {x y : ℕ} {lam : ℕ → ℂ}

theorem regular_flip (P : Finset ℕ) (N H : ℝ) (d : Block) (lam : ℕ → ℂ) (s t : ℕ) :
    regular P N H d lam t s = conj (regular P N H d lam s t) := by
  simp only [regular,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : Good s u t v
  · rw [ite_eq_left h,ite_eq_left h.flip,weighted,weighted,corr_flip d N H s u t v,
      map_mul,map_mul,starRingEnd_self_apply,mul_comm (lam t)]
  · rw [ite_eq_right h,ite_eq_right (fun k : Good t v s u => h k.flip),map_zero]

theorem part_regular (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) (x y : ℕ) :
    part Q (regular P N H d lam) x y = ∑ u ∈ P, slice P Q N H d lam x y u := by
  simp only [slice,chunk,mul_sum]
  rw [sum_comm,part]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (t := box (Q/y))]
  refine sum_congr rfl fun b _ => ?_
  rw [regular,ite_sum_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : Split x y a b
  · by_cases hg : Good (x*a) u (y*b) v
    · rw [ite_eq_left h,ite_eq_left hg,ite_eq_left (safe.mpr ⟨h,hg⟩)]; rfl
    · rw [ite_eq_left h,ite_eq_right hg,ite_eq_right (fun k => hg (safe.mp k).2),mul_zero]
  · rw [ite_eq_right h,ite_eq_right (fun k => h (safe.mp k).1),mul_zero]

theorem regular_ordered (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hx : x ∈ upto (2*Q)) (hy : y ∈ upto (2*Q)) (hyx : y ≤ x) (lam : ℕ → ℂ) :
    ‖part Q (regular P N H d lam) x y‖ ≤
      load Q lam x * load Q lam y * (64*U*L^5*√(√(main7 Q U H R))) := by
  rw [part_regular]
  have h1 := load_nn Q lam x; have h2 := load_nn Q lam y; have h3 := hL.pos; have h4 := h.up
  have hq := h.qp
  obtain ⟨hp,hq'⟩ := (mem_upto (by positivity)).mp hx
  refine (norm_sum_le ..).trans ((sum_pos_bound (fun u hu => slice_bound h hp (upto_pos hy)
    hu lam hL hyx hq')).trans ?_)
  exact (mul_le_mul_of_nonneg_right h.card (by positivity)).trans (by apply le_of_eq; ring)

theorem part_bound (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hx : x ∈ upto (2*Q)) (hy : y ∈ upto (2*Q)) (lam : ℕ → ℂ) :
    ‖part Q (regular P N H d lam) x y‖ ≤
      load Q lam x * load Q lam y * (64*U*L^5*√(√(main7 Q U H R))) := by
  rcases le_total y x with h'|h'
  · exact regular_ordered h hL hx hy h' _
  · rw [flip_part Q (regular_flip P N H d lam),Complex.norm_conj,mul_comm (load Q lam x)]
    exact regular_ordered h hL hy hx h' _

/-- All off-diagonal terms with distinct amplifier primes coprime to both moduli.
This includes the sum over common prime powers, with no pointwise bound on lam. -/
theorem off_sum_bound (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hw : ∑ q ∈ box Q, ‖lam q‖^2 ≤ Q) :
    ‖offSum P Q N H d lam‖ ≤ L^8 * Q * U * √(√(main7 Q U H R)) := by
  rw [offSum,sum_parts h.qp.le]
  have hh := hL.mono h.xp (le_self_pow₀ (by linarith [h.xp]) (by decide : (8:ℕ) ≠ 0))
  have hl := hL.pos; have hq := h.qp; have hu := h.up
  refine (norm_sum_le ..).trans ((sum_le_sum (fun p hp => part_bound h hL
    (mem_product.mp (mem_filter.mp hp).1).1 (mem_product.mp (mem_filter.mp hp).1).2 lam)).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (rad_sum hh hq.le h.qx hw) (by positivity)).trans ?_
  calc
    _ = L^7 * 64 * Q * U * √(√(main7 Q U H R)) := by ring
    _ ≤ L^7 * L * Q * U * √(√(main7 Q U H R)) := by
      have hc : 64 ≤ L := (by norm_num : (64:ℝ) ≤ 2^20).trans hL.large
      gcongr
    _ = _ := by ring
