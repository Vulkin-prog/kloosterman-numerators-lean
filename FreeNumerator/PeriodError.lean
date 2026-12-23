module

public import FreeNumerator.Period

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


open Weights DirichletCharacter PrimeVariance

lemma principal_mass [NeZero q] : ∑ x, ‖(1 : DC q) x‖ = (q.totient:ℝ) := by
  have he (x : ZMod q) : (‖(1 : DC q) x‖ : ℂ) = (1:DC q) x := by
    by_cases h : IsUnit x
    · simp [MulChar.one_apply h]
    simp [MulChar.map_nonunit _ h]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,he,MulChar.sum_one_eq_card_units,card_units_eq_totient,
    Complex.ofReal_natCast]

lemma row_mass [NeZero q] (c n : ℕ) : ∑ x, ‖Drow q c n x‖ ≤ 2 := by
  by_cases hn : n.Coprime q
  · have ht := Nat.totient_pos.mpr (NeZero.pos q)
    simp only [Drow,ite_eq_left hn]
    refine (sum_le_sum (fun x _ => norm_sub_le _ _)).trans ?_
    have he (y : ZMod q) : ∑ x : ZMod q, ‖if x = y then (1:ℂ) else 0‖ = 1 := by
      rw [sum_eq_single y] <;> simp +contextual
    simp only [sum_add_distrib,he,norm_div,Complex.norm_natCast,← sum_div,principal_mass,
      div_self (by positivity : (q.totient:ℝ) ≠ 0)]
    norm_num
  simp [Drow,hn]

lemma partial_mass [NeZero q] (c n : ℕ) (s : Finset (ZMod q)) :
    ‖∑ x ∈ s, Drow q c n x‖ ≤ 1 := by
  have hz := sum_add_sum_compl s (Drow q c n)
  rw [Drow_zero] at hz
  have he : ‖∑ x ∈ sᶜ, Drow q c n x‖ = ‖∑ x ∈ s, Drow q c n x‖ := by
    rw [eq_neg_of_add_eq_zero_right hz,norm_neg]
  have hi := sum_add_sum_compl s (fun x => ‖Drow q c n x‖)
  have h := add_le_add (norm_sum_le s (Drow q c n)) (norm_sum_le sᶜ (Drow q c n))
  rw [he,hi] at h
  linarith [row_mass (q := q) c n]

lemma remainder [NeZero q] (c n a : ℕ) (hr : r < q) :
    ‖∑ i ∈ range r, Drow q c n ((a+i:ℕ):ZMod q)‖ ≤ 1 := by
  let f (i : ℕ) := ((a+i:ℕ):ZMod q)
  have hi : Set.InjOn f (range r) := by
    intro i hi j hj he
    simp only [f,Nat.cast_add,add_right_inj] at he
    exact ((natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
      ((mem_range.mp hi).trans hr) ((mem_range.mp hj).trans hr)
  have hh := partial_mass c n ((range r).image f)
  rw [sum_image hi] at hh
  exact hh

/-- Uniform error at most one, including short intervals, q = 1 and
nonunit values of n. -/
theorem period_error (hq : 0 < q) (hc : c.Coprime q) (hj : Segment M J) (n : ℕ) :
    ‖∑ m ∈ J, delta q c (m*n)‖ ≤ 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a,ha⟩ := hj.ap.sum (by decide : 0 < 1) (fun m => Drow q c n m)
  simp only [mul_one] at ha
  simp_rw [← Drow_nat hc]
  rw [ha]
  conv_lhs =>
    arg 1
    arg 1
    rw [← Nat.div_add_mod J.card q, mul_comm q,add_comm]
  rw [sum_range_add]
  simp_rw [← Nat.add_assoc a (J.card%q)]
  rw [many_runs _ _ (Drow q c n),Drow_zero,mul_zero,add_zero]
  exact remainder _ _ _ (Nat.mod_lt _ hq)
