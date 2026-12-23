module

public import FreeNumerator.WeightData

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}


theorem second_moment (p : Logs X Z) (hy : 0 ≤ Y) (hx : Y ≤ 2*X) :
    ∑ d ∈ upto Y, (d.divisors.card:ℝ)^2 ≤ Y*Z^3 := by
  have hz := p.pos
  have he (n : ℕ) :
      (n.divisors.card:ℝ)^2 = ∑ _ ∈ n.divisors, (n.divisors.card:ℝ) := by simp [sq]
  simp_rw [he]
  rw [split_factors hy]
  refine (sum_le_sum (fun _ hd => factor_avg p hx hy (upto_pos hd))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (p.weighted_tau hx hy) (by positivity)).trans_eq (by ring)

theorem low_count (hq : 0 < q) (hf : 0 ≤ F) :
    ((pool (window 1 F) q).card:ℝ) ≤ F^2 := by
  let : NeZero q := ⟨hq.ne'⟩
  let S := (window 1 F).filter (· ∣ q)
  have hs : S ⊆ upto F := (filter_subset ..).trans (filter_subset ..)
  have he : ((pool (window 1 F) q).card:ℝ) =
      ∑ f ∈ S, ∑ χ : DC q with χ.conductor = f, (1:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      charges (q := q) (T := window 1 F) (fun _ => (1:ℝ))
  rw [he,sq]
  refine (sum_pos_bound ?_).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr <| card_le_card hs).trans (upto_card hf)) hf)
  intro f hf'
  let : NeZero f := ⟨(upto_pos (hs hf')).ne'⟩
  rw [sum_conductor (mem_filter.mp hf').2,sum_const,nsmul_eq_mul,mul_one]
  have hc : (primitive f).card ≤ f := by
    refine le_trans (card_le_univ _) ?_
    rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le f
  exact (Nat.cast_le.mpr hc).trans ((mem_upto hf).mp (hs hf')).2

theorem divisor_rms (p : Logs X Z) (hq : 0 < Q) (hx : Q ≤ X)
    (hb : 0 ≤ B) {w : ℕ → ℂ}
    (h : ∀ q ∈ box Q, ‖w q‖ ≤ (q.divisors.card:ℝ)*B/q) :
    rms Q w ≤ Z^2 * B := by
  have hz := p.pos
  have hs : box Q ⊆ upto (2*Q) := fun _ h => (mem_upto (by positivity)).mpr
    ⟨pos_box h,le_box hq.le h⟩
  have hd : ∑ q ∈ box Q, (q.divisors.card:ℝ)^2 ≤ 2*Q*Z^3 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (second_moment p (by positivity) (by gcongr))
  refine le_of_sq_le_sq ?_ (by positivity)
  have hh (q : ℕ) (h' : q ∈ box Q) : ‖w q‖^2 ≤
      (q.divisors.card:ℝ)^2 * (B/Q)^2 := by
    rw [← mul_pow,← mul_div_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) ((h q h').trans
      (div_le_div_of_nonneg_left (by positivity) hq ((mem_box hq.le).mp h').1.le)) _
  rw [rms_sq hq.le]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh) hq.le).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) hq.le).trans ?_
  calc
    _ = 2*Z^3*B^2 := by field_simp
    _ ≤ Z*Z^3*B^2 := by gcongr; exact p.extra (by norm_num)
    _ = _ := by ring
