module

public import FreeNumerator.Basic
public import PrimeVariance.SieveNorm

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real PrimeVariance

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {f g : ι → ℂ} {X B c : ℝ}

def l2 (S : Finset ι) (f : ι → ℂ) := √(∑ i ∈ S, ‖f i‖^2)
theorem l2_nn (S : Finset ι) (f : ι → ℂ) : 0 ≤ l2 S f := sqrt_nonneg _
theorem l2_sq (S : Finset ι) (f : ι → ℂ) : l2 S f ^ 2 = ∑ i ∈ S, ‖f i‖^2 :=
  sq_sqrt (by positivity)

theorem l2_congr (h : ∀ i ∈ S, ‖f i‖ = ‖g i‖) : l2 S f = l2 S g := by
  unfold l2; congr 1; exact sum_congr rfl fun i hi => by rw [h i hi]

theorem l2_mono (h : ∀ i ∈ S, ‖f i‖ ≤ ‖g i‖) : l2 S f ≤ l2 S g :=
  Real.sqrt_le_sqrt (sum_le_sum fun _ hi => pow_le_pow_left₀ (norm_nonneg _) (h _ hi) _)

theorem l2_smul (S : Finset ι) (f : ι → ℂ) (hc : 0 ≤ c) :
    l2 S (fun i => (c:ℂ)*f i) = c*l2 S f := by
  simp only [l2,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    mul_pow,← mul_sum,sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

theorem l2_dot (S : Finset ι) (g f : ι → ℂ) :
    ‖∑ i ∈ S, g i*f i‖ ≤ l2 S g * l2 S f := by
  apply le_of_sq_le_sq _ (mul_nonneg (l2_nn ..) (l2_nn ..))
  rw [mul_pow,l2_sq,l2_sq]
  exact cauchy_sum ..

theorem l2_one {i : ι} (hi : i ∈ S) (f : ι → ℂ) : ‖f i‖ ≤ l2 S f := by
  apply le_of_sq_le_sq _ (l2_nn ..)
  rw [l2_sq]; exact single_le_sum (f := fun i => ‖f i‖^2) (fun _ _ => sq_nonneg _) hi

theorem l2_zero (hf : l2 S f = 0) : ∀ i ∈ S, f i = 0 :=
  fun _ hi => norm_le_zero_iff.mp ((l2_one hi f).trans_eq hf)

theorem l2_le {f : ι → ℂ} (hb : 0 ≤ B)
    (h : ∀ g : ι → ℂ, ‖∑ i ∈ S, g i * f i‖ ≤ l2 S g * B) : l2 S f ≤ B := by
  rcases (l2_nn S f).eq_or_lt with he|hf
  · exact he.symm.le.trans hb
  have hh := h (fun i => conj (f i))
  have he : l2 S (fun i => conj (f i)) = l2 S f :=
    l2_congr fun _ _ => Complex.norm_conj _
  have hid : (∑ i ∈ S, conj (f i) * f i) = ((l2 S f ^ 2:ℝ):ℂ) := by
    rw [l2_sq,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [Complex.ofReal_pow,mul_comm,Complex.mul_conj']
  rw [hid,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),he,sq] at hh
  exact le_of_mul_le_mul_left hh hf

/-- Homogeneity even for a vector that vanishes only on the summation set. -/
theorem rescale (hx : 0 < X) (hb : 0 ≤ B) (F : ℝ → ℝ)
    (hom : ∀ c : ℝ, 0 ≤ c → F c = c*F 1)
    (h : ∀ c : ℝ, 0 ≤ c → ∑ i ∈ S, ‖(c:ℂ)*f i‖^2 ≤ X → F c ≤ √X * B) :
    F 1 ≤ l2 S f * B := by
  have ht (a : ℝ) (ha : 0 ≤ a) (he : a * l2 S f ≤ √X) : a*F 1 ≤ √X * B := by
    rw [← hom a ha]
    apply h a ha
    rw [← l2_sq S (fun i => (a:ℂ)*f i),l2_smul _ _ ha]
    exact (pow_le_pow_left₀ (mul_nonneg ha (l2_nn ..)) he 2).trans_eq (sq_sqrt hx.le)
  rcases (l2_nn S f).eq_or_lt with hf|hf
  · rw [← hf,zero_mul]
    by_contra! hh
    obtain ⟨a,ha⟩ := exists_gt (√X * B / F 1)
    have ha' := (show 0 ≤ √X * B / F 1 by positivity).trans ha.le
    exact (not_le_of_gt ((div_lt_iff₀ hh).mp ha)) (ht a ha' (by rw [← hf,mul_zero]; positivity))
  · have hh := ht (√X/l2 S f) (by positivity) (div_mul_cancel₀ _ hf.ne').le
    rw [div_mul_eq_mul_div,div_le_iff₀ hf,mul_assoc,mul_comm B] at hh
    exact le_of_mul_le_mul_left hh (by positivity)

theorem l2_test (hx : 0 < X) (hb : 0 ≤ B)
    (h : ∀ g : ι → ℂ, ∑ i ∈ S, ‖g i‖^2 ≤ X → ‖∑ i ∈ S, g i*f i‖ ≤ √X * B) :
    l2 S f ≤ B := by
  apply l2_le hb
  intro g
  let F (c : ℝ) := ‖∑ i ∈ S, (c:ℂ)*g i*f i‖
  have hh : F 1 = ‖∑ i ∈ S, g i*f i‖ := by simp [F]
  rw [← hh]
  refine rescale (f := g) (S := S) hx hb F ?_ (fun _ _ => h _)
  intro c hc
  rw [hh]
  simp only [F,mul_assoc,← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

theorem l2_add (S : Finset ι) (f g : ι → ℂ) :
    l2 S (fun i => f i + g i) ≤ l2 S f + l2 S g := by
  apply l2_le (add_nonneg (l2_nn ..) (l2_nn ..))
  intro a
  simp only [mul_add,sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (l2_dot ..) (l2_dot ..))

theorem l2_sum (S : Finset ι) (T : Finset κ) (f : κ → ι → ℂ) :
    l2 S (fun i => ∑ j ∈ T, f j i) ≤ ∑ j ∈ T, l2 S (f j) := by
  apply l2_le (sum_nonneg fun _ _ => l2_nn ..)
  intro a
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (norm_sum_le ..).trans <| sum_le_sum fun _ _ => l2_dot ..


theorem l2_const (S : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ S, ‖f i‖ ≤ B) :
    l2 S f ≤ √(S.card:ℝ) * |B| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_sq,mul_pow,Real.sq_sqrt (by positivity),sq_abs]
  exact sum_pos_bound fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h _ hi) 2

theorem l2_point (S : Finset ι) (f g : ι → ℂ) (hc : 0 ≤ c)
    (h : ∀ i ∈ S, ‖f i‖ ≤ c*‖g i‖) : l2 S f ≤ c*l2 S g := by
  rw [← l2_smul S g hc]
  refine l2_mono fun i hi => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact h i hi

theorem l2_real (S : Finset ι) (f : ι → ℝ) :
    (l2 S (fun i => (f i:ℂ)))^2 = ∑ i ∈ S, (f i)^2 := by
  simp only [l2_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem l2_sub {U : Finset ι} (h : U ⊆ S) (f : ι → ℂ) : l2 U f ≤ l2 S f :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg h (by intros; positivity))

theorem l2_l1 (S : Finset ι) (f : ι → ℂ) : ∑ i ∈ S, ‖f i‖ ≤ √(S.card:ℝ)*l2 S f := by
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (l2_nn ..))
  rw [mul_pow,sq_sqrt (by positivity),l2_sq]
  exact sum_sq_bound

