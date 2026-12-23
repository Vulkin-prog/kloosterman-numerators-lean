module

public import FreeNumerator.Intervals

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Cut
variable {ι : Type*} {S : Finset ι} {N X L B : ℝ} {I : ι → Finset ℕ}
    {q : ℕ} [NeZero q]

def multiplier (I : Finset ℕ) (h : ZMod q) := kernel I h / (weight h:ℂ)

lemma multiplier_bound {T : Finset ℕ} (ht : Segment N T) (hn : 0 ≤ N)
    (hq : 2*N ≤ (q:ℝ)) (h : ZMod q) : ‖multiplier T h‖ ≤ 1 := by
  rw [multiplier,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _),
    div_le_one (weight_pos _)]
  exact kernel_bound ht hn hq h

theorem identity {T : Finset ℕ} (ht : Segment N T) (hq : ⌊2*N⌋₊ < q) (f : ℕ → ℂ) :
    ∑ n ∈ T, f n = ∑ h : ZMod q, (weight h:ℂ) *
      ∑ n ∈ box N, multiplier T h * twist h n * f n := by
  simp only [mul_sum]
  rw [sum_comm]
  have he (n : ℕ) (hn : n ∈ box N) :
      ∑ h : ZMod q, (weight h:ℂ) * (multiplier T h * twist h n * f n) =
      if n ∈ T then f n else 0 := by
    have hh (h : ZMod q) : (weight h:ℂ) * (multiplier T h * twist h n * f n) =
        kernel T h * twist h n * f n := by
      rw [multiplier,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (weight_pos h).ne')]
    simp_rw [hh]
    rw [← sum_mul,inversion ht hq hn]
    split <;> simp
  rw [sum_congr rfl he,← sum_filter]
  congr 1; ext n
  exact ⟨fun h => mem_filter.mpr ⟨ht.sub h,h⟩,fun h => (mem_filter.mp h).2⟩

/-- Give every row its own interval. The modulation on n is shared by all rows. -/
theorem remove (hL : Scale X L) (hn : 0 ≤ N) (hx : 2*N ≤ X) (hb : 0 ≤ B)
    (hi : ∀ i ∈ S, Segment N (I i)) (f : ι → ℕ → ℂ)
    (h : ∀ (a : ι → ℂ) (b : ℕ → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) →
      (∀ n : ℕ, ‖b n‖ = 1) → ‖∑ i ∈ S, ∑ n ∈ box N, a i * b n * f i n‖ ≤ B) :
    ‖∑ i ∈ S, ∑ n ∈ I i, f i n‖ ≤ L^2 * B := by
  let m := ⌊2*N⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  let : NeZero m := ⟨hm.ne'⟩
  have hq : ⌊2*N⌋₊ < m := Nat.lt_succ_self _
  have hm' : 2*N ≤ (m:ℝ) := by simpa [m] using (Nat.lt_floor_add_one (2*N)).le
  have hh : (m:ℝ) ≤ X^2 := by
    unfold m; push_cast; nlinarith [Nat.floor_le (by positivity : 0 ≤ 2*N),hL.base]
  have hlog := (Real.log_le_log (by positivity) hh).trans (show Real.log (X^2) ≤ 2*L by
    rw [Real.log_pow]; norm_num; linarith [hL.log])
  have hw : (∑ j : ZMod m, weight j) ≤ L^2 := by
    have hc := hL.large
    refine (weight_sum m).trans ?_
    norm_num at hc; nlinarith
  rw [sum_congr rfl (fun i hi' => identity (hi i hi') hq (f i)),sum_comm]
  refine (norm_sum_le ..).trans <| le_trans ?_ (mul_le_mul_of_nonneg_right hw hb)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
  exact mul_le_mul_of_nonneg_left (h _ _ (fun i hi' => multiplier_bound (hi i hi') hn hm' j)
    (twist_norm _)) (weight_pos _).le

