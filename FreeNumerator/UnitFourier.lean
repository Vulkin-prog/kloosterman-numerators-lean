module

public import FreeNumerator.Farey
public import FreeNumerator.UnitBlock

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod PrimeVariance Real
namespace Additive
variable {W N X L : ℝ} {β : ℕ → ℂ} {q l b : ℕ} {c : ℕ → ℕ} {I : ℕ → Finset ℕ}


open RML.ExpSum.Weil

theorem std (q : ℕ) [NeZero q] (j : ZMod q) (n : ℕ) :
    stdAddChar (j*(n:ZMod q)) = phase ((n:ℝ)*(j.val/(q:ℝ))) := by
  have he := phase_std (q := q) ((j.val:ℤ)*n)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,natCast_zmod_val] at he
  rw [he]; push_cast; ring_nf

theorem dft_kl (q : ℕ) [NeZero q] (b : ℤ) (j : ZMod q) :
    ZMod.dft (reciprocalPhase q (b:ZMod q)) j = Kl.K q b (-(j.val:ℤ)) := by
  rw [ZMod.dft_apply,Kl.K,← sum_reciprocalPhase_eq_kloostermanUnitSum]
  simp only [smul_eq_mul,Int.cast_neg,Int.cast_natCast,natCast_zmod_val,neg_mul]
  exact sum_congr rfl fun x _ => by rw [mul_comm x]

theorem invert (q : ℕ) [NeZero q] (b : ℤ) (n : ℕ) :
    recPhase q (b:ZMod q) n = (q:ℂ)⁻¹ *
    ∑ j : ZMod q, Kl.K q b (-(j.val:ℤ)) * phase ((n:ℝ)*(j.val/(q:ℝ))) := by
  have hi := congrFun (ZMod.dft.symm_apply_apply (reciprocalPhase q (b:ZMod q))) (n:ZMod q)
  rw [ZMod.invDFT_apply] at hi
  rw [recPhase_std,← hi]
  simp only [smul_eq_mul,dft_kl]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← std q j n]; ring

theorem Ksum_fourier (q : ℕ) [NeZero q] (b : ℤ) (β : ℕ → ℂ) (N : ℝ) :
    Ksum β q b (box N) = (q:ℂ)⁻¹ * ∑ j : ZMod q, Kl.K q b (-(j.val:ℤ)) *
      Z β N (j.val/(q:ℝ)) := by
  simp only [Ksum,invert,mul_sum,Z]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def reduced (β : ℕ → ℂ) (N : ℝ) (l : ℕ) :=
  ∑ v ∈ units l, ‖Z β N ((v:ℝ)/l)‖

theorem Ksum_reduced (q : ℕ) [NeZero q] (b : ℤ) (hb : IsUnit (b : ZMod q)) (β : ℕ → ℂ)
    (N : ℝ) :
    ‖Ksum β q b (box N)‖ ≤ (q.divisors.card : ℝ)^3 / √(q:ℝ) *
      ∑ l ∈ q.divisors, reduced β N l := by
  have hp := NeZero.pos q
  rw [Ksum_fourier,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  have he : ∑ l ∈ q.divisors, reduced β N l = ∑ j : ZMod q, ‖Z β N (j.val/(q:ℝ))‖ :=
    (sum_reduced q (fun θ => ‖Z β N θ‖)).symm.trans (sum_val q (fun j => ‖Z β N (j/(q:ℝ))‖)).symm
  rw [he,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (Kl.unit_estimate q b _ hb) (by positivity)).trans ?_) (norm_nonneg _)
  have := Real.sqrt_pos.mpr (by positivity : 0 < (q:ℝ))
  apply le_of_eq; field_simp
  rw [sq_sqrt (by positivity),mul_comm]

theorem reduced_square (β : ℕ → ℂ) (N : ℝ) (l : ℕ) :
    reduced β N l ^ 2 ≤ l * energy β N l :=
  sum_sq_bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| unit_card l) (energy_nn ..))

theorem Ksum_square (hL : Scale X L) (hw : 0 < W) (hx : 2*W ≤ X) (hq : q ∈ box W)
    (hb : b.Coprime q) (β : ℕ → ℂ) (N : ℝ) :
    ‖Ksum β q b (box N)‖^2 ≤ L^7/W * ∑ l ∈ q.divisors, l * energy β N l := by
  have hp := pos_box hq
  let : NeZero q := ⟨hp.ne'⟩
  have ht := hL.divisors ((le_box hw.le hq).trans hx)
  have hb' : IsUnit ((b:ℤ):ZMod q) := by rw [Int.cast_natCast]; exact unit_nat hb
  refine (pow_le_pow_left₀ (norm_nonneg _) (Ksum_reduced q b hb' β N) 2).trans ?_
  rw [mul_pow,div_pow,sq_sqrt (by positivity)]
  have he := (sum_sq_bound (S := q.divisors) (f := reduced β N)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => reduced_square β N l) (by positivity))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun l _ => mul_nonneg (by positivity) (energy_nn ..))
  rw [div_mul_eq_mul_div,← pow_mul,← pow_succ]
  have hl := hL.pos
  have := ((mem_box hw.le).mp hq).1.le
  gcongr
