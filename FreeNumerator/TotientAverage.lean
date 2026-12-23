module

public import FreeNumerator.FactorSums

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Examples
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}



lemma series_two (n : ℕ) :
    ∑ d ∈ Ioc 0 n, (1:ℝ)/(d:ℝ)^2 ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    push_cast
    refine le_trans (add_le_add_left ih _) ?_
    have h : (0:ℝ) ≤ n := by positivity
    field_simp
    linarith

lemma series_upto (Y : ℝ) : ∑ d ∈ upto Y, (1:ℝ)/(d:ℝ)^2 ≤ 2 :=
  (series_two _).trans (sub_le_self _ (by positivity))

lemma tau_series (hy : 0 ≤ Y) : ∑ d ∈ upto Y, (d.divisors.card:ℝ)/d^2 ≤ 4 := by
  calc
    _ = ∑ n ∈ upto Y, ∑ _ ∈ n.divisors, (1:ℝ)/n^2 := by simp [div_eq_mul_inv]
    _ = ∑ d ∈ upto Y, (1:ℝ)/d^2 * ∑ m ∈ upto (Y/d), (1:ℝ)/m^2 := by
      rw [split_factors hy]
      simp only [Nat.cast_mul,mul_pow,one_div,mul_inv,mul_sum]
    _ ≤ ∑ d ∈ upto Y, (1:ℝ)/d^2 * 2 :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (series_upto _) (by positivity)
    _ ≤ _ := by rw [← sum_mul]; linarith [series_upto Y]

def ratio (n : ℕ) := (n:ℝ) / n.totient

lemma at_divisors (hq : 0 < q) :
    ratio q ≤ ∑ d ∈ q.divisors, (d.divisors.card:ℝ)/d := by
  have ht := Nat.totient_pos.mpr hq
  calc
    _ = ∑ d ∈ q.divisors, ((q/d).totient:ℝ)/q.totient := by
      rw [ratio,← sum_div,← Nat.cast_sum,Nat.sum_div_divisors q Nat.totient,Nat.sum_totient]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hn := Nat.pos_of_mem_divisors hd
      have hp := Nat.totient_pos.mpr hn
      have h := Nat.totient_super_multiplicative (q/d) d
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at h
      refine le_trans (b := 1/(d.totient:ℝ)) ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact_mod_cast h
      · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact (div_le_iff₀ (by positivity)).mp (phi_ratio hn)

theorem average_ratio (hy : 0 ≤ Y) : ∑ k ∈ upto Y, ratio k ≤ 4*Y := by
  calc
    _ ≤ ∑ k ∈ upto Y, ∑ d ∈ k.divisors, (d.divisors.card:ℝ)/d :=
      sum_le_sum fun _ hk => at_divisors (upto_pos hk)
    _ = ∑ d ∈ upto Y, (upto (Y/d)).card * ((d.divisors.card:ℝ)/d) := by
      rw [split_factors hy]; simp
    _ ≤ ∑ d ∈ upto Y, ((d.divisors.card:ℝ)/d^2)*Y := by
      refine sum_le_sum fun d _ => ?_
      refine (mul_le_mul_of_nonneg_right (upto_card (by positivity : 0 ≤ Y/d))
        (by positivity)).trans_eq ?_
      rw [div_mul_div_comm,sq]; ring
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (tau_series hy) hy

theorem box_ratio (h : 0 ≤ R) : ∑ k ∈ box R, ratio k ≤ 8*R := by
  have he : box R ⊆ upto (2*R) := fun _ hi => mem_Ioc.mpr ⟨pos_box hi,(mem_Ioc.mp hi).2⟩
  exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by unfold ratio; positivity)).trans
    ((average_ratio (by positivity)).trans_eq (by ring))

