module

public import FreeNumerator.Center
public import FreeNumerator.Circular

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


theorem common_grid {x y : ℝ} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hd : 0 < d) {m n : ℕ} (hm : (d:ℝ)*x = m) (hn : (d:ℝ)*y = n)
    (ht : (d:ℝ)*(circ (ξ-x)+circ (ξ-y)) < 1) : x = y := by
  let i := round (ξ-x)
  let j := round (ξ-y)
  let z := (m:ℤ)-n+d*(i-j)
  have he : (z:ℝ) = d*((ξ-y-j)-(ξ-x-i)) := by
    unfold z; push_cast; rw [← hm,← hn]; ring
  have hh : |(z:ℝ)| < 1 := by
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ht
    rw [add_comm]; exact abs_sub _ _
  have hz : z = 0 := by
    have hu : |z| < 1 := by exact_mod_cast hh
    exact by_contra fun h => hu.not_ge (Int.one_le_abs h)
  rw [hz,Int.cast_zero] at he
  have he' := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  have he'' : ((j-i : ℤ):ℝ) = x-y := by push_cast; linarith
  have h1 : j-i < 1 := by exact_mod_cast (show ((j-i : ℤ):ℝ) < 1 by linarith)
  have h2 : -1 < j-i := by exact_mod_cast (show -1 < ((j-i : ℤ):ℝ) by linarith)
  rw [show j-i=0 by omega,Int.cast_zero] at he''
  exact sub_eq_zero.mp he''.symm

lemma frac01 (ha : a < d) : 0 ≤ (a:ℝ)/d ∧ (a:ℝ)/d < 1 := by
  have hd : 0 < d := by omega
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩

theorem same_grid (ha : a < d) (hb : b < d)
    (h : (d:ℝ)*(circ (ξ-(a:ℝ)/d)+circ (ξ-(b:ℝ)/d)) < 1) : a = b := by
  have hd : 0 < d := by omega
  have he := common_grid (frac01 ha) (frac01 hb) hd (m := a) (n := b)
    (by field_simp) (by field_simp) h
  field_simp at he
  exact_mod_cast he

/-- At most one rational in the local window on the circle. -/
def closeTo (M D ξ : ℝ) (d v : ℕ) : Prop :=
  v ∈ units d ∧ (d:ℝ) ≤ D ∧ circ (ξ-(v:ℝ)/d) ≤ √D/M

theorem close_unique {d' v' : ℕ} (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) (h' : closeTo M D ξ d' v') : d = d' ∧ v = v' := by
  obtain ⟨hv,hd,h⟩ := h; obtain ⟨hv',hd',h'⟩ := h'
  obtain ⟨ha,hc⟩ := unit_iff.mp hv; obtain ⟨hb,hc'⟩ := unit_iff.mp hv'
  have hp : 0 < d := by omega
  have hp' : 0 < d' := by omega
  have he : (v:ℝ)/d = (v':ℝ)/d' := by
    refine common_grid (ξ := ξ) (frac01 ha) (frac01 hb) (Nat.mul_pos hp hp') (m := d'*v) (n := d*v')
      (by push_cast; field_simp) (by push_cast; field_simp) ?_
    rw [Nat.cast_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add h h') (by positivity)) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul hd hd' (by positivity) hD.le) (by positivity)) ?_
    rw [← add_div,← mul_div_assoc,div_lt_one hm]; linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have heb : v*d' = v'*d := by exact_mod_cast he
  have hh : d = d' := Nat.dvd_antisymm
    (hc.symm.dvd_of_dvd_mul_left (by rw [heb]; exact dvd_mul_left ..))
    (hc'.symm.dvd_of_dvd_mul_left (by rw [← heb]; exact dvd_mul_left ..))
  subst d'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hp heb⟩
