module

public import FreeNumerator.Free
public import FreeNumerator.Period
public import FreeNumerator.TotientAverage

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



open Weights

/-- One weight for the entire dyad of moduli. -/
def coherent (d : ℕ) (n : ℕ) := conj (recPhase d 1 n)

theorem coherent_bound (d n : ℕ) : ‖coherent d n‖ ≤ 1 := by
  rw [coherent,Complex.norm_conj]; exact recPhase_norm ..

theorem coherent_point (hk : 0 < k) (hd : 0 < d) (n : ℕ) :
    coherent d n * recPhase (k*d) (k:ZMod (k*d)) n =
      if n.Coprime (k*d) then (1:ℂ) else 0 := by
  have he := reduce_phase hk hd 1 n
  rw [mul_one,Nat.cast_one] at he
  rw [he,coherent]
  by_cases hn : n.Coprime k
  · rw [ite_eq_left hn]
    by_cases hu : n.Coprime d
    · rw [ite_eq_left (hn.mul_right hu),recPhase,ite_eq_left hu,
        Complex.conj_mul',ch_norm]; norm_num
    rw [ite_eq_right (fun h => hu (Nat.coprime_mul_iff_right.mp h).2),
      recPhase,ite_eq_right hu,mul_zero]
  rw [ite_eq_right hn,mul_zero,ite_eq_right (fun h => hn (Nat.coprime_mul_iff_right.mp h).1)]

theorem coherent_count (hk : 0 < k) (hd : 0 < d) (I : Finset ℕ) :
    Ksum (coherent d) (k*d) k I =
      ((I.filter (fun n => n.Coprime (k*d))).card:ℂ) := by
  simp only [Ksum,Int.cast_natCast,coherent_point hk hd,← sum_filter]
  simp

/-- A power of two makes the exact coprimality period at most 2k.
There is no loss from using a large denominator d. -/
theorem shorter (hk : 0 < k) (hj : 0 < j) (Q : ℝ) :
    Ksum (coherent (2^j)) (k*2^j) k (whole Q (k*2)) =
      (periods Q (k*2):ℂ) * (k*2).totient := by
  let : NeZero (k*2) := ⟨by positivity⟩
  have he (n : ℕ) : coherent (2^j) n * recPhase (k*2^j) (k:ZMod (k*2^j)) n =
      (1 : DC (k*2)) n := by
    have hiff : n.Coprime (k*2^j) ↔ n.Coprime (k*2) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hj]
    rw [coherent_point hk (by positivity)]
    by_cases hn : n.Coprime (k*2)
    · rw [ite_eq_left (hiff.mpr hn),MulChar.one_apply (unit_nat hn)]
    rw [ite_eq_right (fun h => hn (hiff.mp h)),MulChar.map_nonunit _ (fun h => hn ((isUnit_iff_coprime ..).mp h))]
  simp only [Ksum,Int.cast_natCast,he,whole,period_sum _ _ (fun x => (1:DC (k*2)) x),
    MulChar.sum_one_eq_card_units,card_units_eq_totient]

lemma periods_half (hq : 0 < q) (hl : (q:ℝ) ≤ Q) :
    Q ≤ 2*(periods Q q:ℝ)*q := by
  have h : 1 ≤ periods Q q := Nat.le_floor (by
    simp only [Nat.cast_one]; exact (one_le_div (by positivity)).mpr hl)
  have he := (div_lt_iff₀ (by positivity : 0 < (q:ℝ))).mp (Nat.lt_floor_add_one (Q/q))
  have hn : (1:ℝ) ≤ periods Q q := by exact_mod_cast h
  change Q < ((periods Q q:ℝ)+1)*q at he
  nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) q)]

lemma at_multiple (hk : 0 < k) (hj : 0 < j) (hd : D ≤ ((2^j:ℕ):ℝ))
    (hQ : ((k*2:ℕ):ℝ) ≤ Q) :
    Q/4 ≤ ratio k * freeMax (coherent (2^j)) Q D (k*2^j) := by
  let d := 2^j
  have hp : 0 < d := by unfold d; positivity
  have hq : 0 < k*2 := by positivity
  have hq' := periods_half hq hQ
  have hu : (1:ℕ) < d := one_lt_pow₀ (by decide) hj.ne'
  have hl := of_lift (Nat.mem_divisors.mpr
    ⟨dvd_mul_left d k,(Nat.mul_pos hk hp).ne'⟩) (unit_iff.mpr ⟨hu,Nat.coprime_one_left _⟩)
  rw [liftNum,mul_one,Nat.mul_div_cancel _ hp] at hl
  have hb : D ≤ (denom (k*d) k:ℝ) := by rw [hl.2.1]; exact hd
  have he : ‖Ksum (coherent d) (k*d) k (whole Q (k*2))‖ ≤
      freeMax (coherent d) Q D (k*d) :=
    Maximum.bound _ hl.1 hb (whole_ok ((Nat.cast_nonneg _).trans hQ) hq)
  dsimp only [d] at he
  rw [shorter hk hj,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at he
  have ht := Nat.totient_pos.mpr hk
  have hv : (k.totient:ℝ) ≤ (k*2).totient := by
    have h := Nat.totient_super_multiplicative k 2
    rw [Nat.totient_two,mul_one] at h; exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans he)
    (by unfold ratio; positivity))
  rw [ratio,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
  push_cast at hq'
  linarith
