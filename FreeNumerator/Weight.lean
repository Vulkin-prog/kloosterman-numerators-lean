module

public import FreeNumerator.Reindex

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {Q X L : ℝ} {w : ℕ → ℂ} {s : Finset ℕ} {x : ℕ}

def load (Q : ℝ) (w : ℕ → ℂ) (x : ℕ) := √(∑ q ∈ box Q with x ∣ q, ‖w q‖^2)

theorem load_nn (Q : ℝ) (w : ℕ → ℂ) (x : ℕ) : 0 ≤ load Q w x := sqrt_nonneg _

theorem load_bound (hq : 0 ≤ Q) (hx : 0 < x) (w : ℕ → ℂ) (hs : s ⊆ box (Q/x)) :
    ∑ a ∈ s, ‖w (x*a)‖^2 ≤ load Q w x ^ 2 := by
  rw [load,sq_sqrt (by positivity)]
  have he : s.image (x*·) ⊆ (box Q).filter (x ∣ ·) := by
    intro q hq'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq'
    exact mem_filter.mpr ⟨(in_scaled hq hx).mp (hs ha),dvd_mul_right ..⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity))
  rw [sum_image (by exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hx eq)]

theorem load_sq (hL : Scale X L) (hq : 0 ≤ Q) (hx : 2*Q ≤ X)
    (hw : ∑ q ∈ box Q, ‖w q‖^2 ≤ Q) :
    ∑ x ∈ upto (2*Q), load Q w x ^ 2 ≤ L * Q := by
  have hh (x : ℕ) : load Q w x ^ 2 = ∑ q ∈ box Q, if x ∣ q then ‖w q‖^2 else 0 := by
    rw [load,sq_sqrt (by positivity),sum_filter]
  simp_rw [hh]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hL.pos.le)
  rw [mul_sum]
  refine sum_le_sum fun q hq' => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : (upto (2*Q)).filter (· ∣ q) ⊆ q.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(pos_box hq').ne'⟩
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr <| card_le_card hs).trans
    (hL.divisors ((le_box hq hq').trans hx))) (by positivity)

lemma support_sum (hL : Scale X L) (hq : 0 ≤ Q) (hx : 2*Q ≤ X) (p : ℕ → ℝ) :
    ∑ z ∈ sameRad Q, (p z.1)^2 ≤ L * ∑ x ∈ upto (2*Q), (p x)^2 := by
  unfold sameRad
  rw [sum_filter,sum_product,mul_sum]
  refine sum_le_sum fun x h => ?_
  dsimp only
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hx' := (mem_upto (by positivity)).mp h
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hL.smooth hx'.1.ne' (hx'.2.trans hx)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have hj' := (mem_upto (by positivity)).mp hj
  exact ⟨hj'.1,hj'.2.trans hx,he.symm.subset⟩

theorem rad_sum (hL : Scale X L) (hq : 0 ≤ Q) (hx : 2*Q ≤ X)
    (hw : ∑ q ∈ box Q, ‖w q‖^2 ≤ Q) :
    ∑ z ∈ sameRad Q, load Q w z.1 * load Q w z.2 ≤ L^2 * Q := by
  let p := load Q w
  have h := (support_sum hL hq hx p).trans
    (mul_le_mul_of_nonneg_left (load_sq hL hq hx hw) hL.pos.le)
  have he : ∑ z ∈ sameRad Q, (p z.2)^2 = ∑ z ∈ sameRad Q, (p z.1)^2 := by
    simp only [sameRad,sum_filter,sum_product]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [eq_comm (a := y.primeFactors)]
  have ha : ∑ z ∈ sameRad Q, p z.1 * p z.2 ≤
      ∑ z ∈ sameRad Q, ((p z.1)^2 + (p z.2)^2)/2 :=
    sum_le_sum fun z _ => by nlinarith [sq_nonneg (p z.1 - p z.2)]
  simp_rw [div_eq_mul_inv,← sum_mul,sum_add_distrib,he] at ha
  change ∑ z ∈ sameRad Q, p z.1 * p z.2 ≤ _
  linarith
