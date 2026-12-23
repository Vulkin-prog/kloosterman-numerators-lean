module

public import FreeNumerator.Chunk

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


open Real

def slice (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) (x y u : ℕ) :=
  ∑ a ∈ box (Q/x), ∑ b ∈ box (Q/y),
    lam (x*a) * conj (lam (y*b)) * chunk P N H d x y a b u

def bill (P : Finset ℕ) (Q N H R : ℝ) (d : Block) (lam : ℕ → ℂ) (x y u : ℕ) :=
  Sample.sampled (firsts Q x y u) (triples P H (R / g x y)) (rows d N x y u)
    (Q/y) H (fun a => ‖lam (x*a)‖) (fun b => ‖lam (y*b)‖)
    (unitD d x y u) (fun b => d.k (y*b)) (fun b => ζ d y b)

theorem slice_le (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (lam : ℕ → ℂ) :
    ‖slice P Q N H d lam x y u‖ ≤ bill P Q N H R d lam x y u := by
  rw [slice,← sum_filter_of_ne (p := fun a => Fixed x y a u) (by
    intro a _ hn; exact of_not_not fun h => hn (by simp [chunk_off P N H d _ h]))]
  refine (norm_sum_le ..).trans (sum_le_sum fun a ha =>
    (norm_sum_le ..).trans <| sum_le_sum fun b hb => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (chunk_le h hx hy ha hb hu) (by positivity)

theorem bill_four (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (lam : ℕ → ℂ) (hL : Scale (X^8) L) (hr : 1 ≤ R / g x y) :
    bill P Q N H R d lam x y u ^ 4 ≤ L^18 * (load Q lam x * load Q lam y)^4 *
      Sample.joint (Q/x) (Q/y) (w x y) U H (R / g x y) y := by
  let : NeZero y := ⟨hy.ne'⟩
  let Z : Finset (ZMod y) := univ
  have hq := h.qp
  have hh := Sample.holder hL (by positivity : 0 < Q / y) (show Z.Nonempty from univ_nonempty)
    (fun z _ => batch h hx hy hu hr z)
    (load_bound hq.le hx lam (filter_subset ..)) (load_bound hq.le hy lam (Subset.refl _))
    (unitD d x y u) (fun _ _ => unitD_isUnit ..) (fun b => d.k (y*b))
    (fun b => ζ d y b) (fun _ _ _ _ => mem_univ _)
  rw [show Z.card = y by rw [show Z = univ by rfl,card_univ,ZMod.card]] at hh
  exact hh

theorem slice_zero (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (lam : ℕ → ℂ) (hr : ¬1 ≤ R / g x y) :
    slice P Q N H d lam x y u = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  rw [chunk_empty h hx ((in_scaled h.qp.le hx).mp ha) ((in_scaled h.qp.le hy).mp hb) hu hr,
    mul_zero]

theorem slice_bound (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (lam : ℕ → ℂ) (hL : Scale (X^8) L) (hyx : y ≤ x) (hxq : (x:ℝ) ≤ 2*Q) :
    ‖slice P Q N H d lam x y u‖ ≤ L^5 * (load Q lam x * load Q lam y) * √(√(main7 Q U H R)) := by
  have hg := gpos (y := y) hx
  have hp : Shared Q H R x y (g x y) :=
    ⟨h.q,by exact_mod_cast hy,by exact_mod_cast hg,by exact_mod_cast hyx,hxq,h.hp,h.hr,h.hq⟩
  have h1 := load_nn Q lam x; have h2 := load_nn Q lam y
  have hl := hL.pos; have hq := h.qp; have hr := h.rp; have hh := h.hp
  have hm : 0 ≤ main7 Q U H R := by unfold main7; positivity
  by_cases hR : 1 ≤ R / g x y
  swap
  · rw [slice_zero h hx hy hu _ hR,norm_zero]; positivity
  have hb := bill_four h hx hy hu lam hL hR
  rw [wcast hx] at hb
  have hz := (pow_le_pow_left₀ (norm_nonneg _) (slice_le h hx hy hu lam) 4).trans
    (hb.trans (mul_le_mul_of_nonneg_left (hp.bound U) (by positivity)))
  have he : √(√(main7 Q U H R))^4 = main7 Q U H R := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hm]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,he,mul_pow]
  refine hz.trans ?_
  calc
    _ = L^18 * 16 * (load Q lam x * load Q lam y)^4 * main7 Q U H R := by ring
    _ ≤ L^18 * L^2 * (load Q lam x * load Q lam y)^4 * main7 Q U H R := by
      have := hL.factor (by norm_num : (16:ℝ) ≤ 1099511627776)
      gcongr
    _ = _ := by ring
