module

public import FreeNumerator.Small
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}


/-- A logarithmic allowance, kept separate from the subpower losses. -/
structure Logs (X Z : ℝ) : Prop where
  x : 1 ≤ X
  big : 2^20 ≤ Z
  log : 32 * (1 + Real.log (2*X)) ≤ Z

theorem Logs.one (p : Logs X Z) : 1 ≤ Z := le_trans (by norm_num) p.big
theorem Logs.pos (p : Logs X Z) : 0 < Z := zero_lt_one.trans_le p.one
theorem Logs.xp (p : Logs X Z) : 0 < X := zero_lt_one.trans_le p.x
theorem Logs.l (p : Logs X Z) : 1 + Real.log (2*X) ≤ Z := by linarith [p.log,p.pos]

theorem Logs.harmonic (p : Logs X Z) (hy : Y ≤ 2*X) :
    ∑ d ∈ upto Y, (d:ℝ)⁻¹ ≤ Z := by
  have hx : 1 ≤ 2*X := by linarith [p.x]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := upto (2*X)) ?_
    (fun _ _ _ => by positivity)) ?_
  · exact fun _ hh => mem_Ioc.mpr ⟨(mem_Ioc.mp hh).1,
      (mem_Ioc.mp hh).2.trans (Nat.floor_mono hy)⟩
  have he : upto (2*X) = Icc 1 ⌊2*X⌋₊ := by ext; simp [upto,Nat.succ_le_iff]
  rw [he]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    (harmonic_floor_le_one_add_log _ hx).trans p.l

theorem tau_prod (a b : ℕ) :
    ((a*b).divisors.card:ℝ) ≤ a.divisors.card * (b.divisors.card:ℝ) := by
  rw [Nat.divisors_mul]
  exact_mod_cast card_mul_le

theorem sum_upto_mul {V : Type*} [AddCommMonoid V] (hy : 0 ≤ Y) (hd : 0 < d) (u : ℕ → V) :
    ∑ n ∈ upto Y with d ∣ n, u n = ∑ m ∈ upto (Y/d), u (d*m) := by
  have hi (m : ℕ) : m ∈ upto (Y/d) ↔ d*m ∈ upto Y := by
    rw [mem_upto (by positivity),mem_upto hy,Nat.mul_pos_iff_of_pos_left hd,
      le_div_iff₀ (by positivity),Nat.cast_mul,mul_comm (d:ℝ)]
  symm
  refine sum_bij' (fun m _ => d*m) (fun n _ => n/d)
    (fun _ h => mem_filter.mpr ⟨(hi _).mp h,dvd_mul_right ..⟩) ?_
    (fun _ _ => Nat.mul_div_cancel_left _ hd)
    (fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2) (fun _ _ => rfl)
  intro n hn
  rw [hi,Nat.mul_div_cancel' (mem_filter.mp hn).2]
  exact (mem_filter.mp hn).1

theorem divisor_subset_upto (hy : 0 ≤ Y) (hn : (n:ℝ) ≤ Y) : n.divisors ⊆ upto Y :=
  fun _ hd => (mem_upto hy).mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))).trans hn⟩

theorem split_factors {V : Type*} [AddCommMonoid V] (hy : 0 ≤ Y) (u : ℕ → ℕ → V) :
    ∑ n ∈ upto Y, ∑ d ∈ n.divisors, u n d =
      ∑ d ∈ upto Y, ∑ m ∈ upto (Y/d), u (d*m) d := by
  have he (n : ℕ) (hn : n ∈ upto Y) :
      ∑ d ∈ n.divisors, u n d = ∑ d ∈ upto Y, if d ∣ n then u n d else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    rw [mem_filter]
    exact ⟨fun h => ⟨divisor_subset_upto hy ((mem_upto hy).mp hn).2 h,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨h.2,(upto_pos hn).ne'⟩⟩
  rw [sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun d hd => by rw [← sum_filter,sum_upto_mul hy (upto_pos hd)]

theorem Logs.mean_tau (p : Logs X Z) (hy : Y ≤ 2*X) (hy' : 0 ≤ Y) :
    ∑ d ∈ upto Y, (d.divisors.card:ℝ) ≤ Y*Z := by
  calc
    _ = ∑ n ∈ upto Y, ∑ _ ∈ n.divisors, (1:ℝ) := by simp
    _ = ∑ d ∈ upto Y, ((upto (Y/d)).card:ℝ) := by rw [split_factors hy']; simp
    _ ≤ ∑ d ∈ upto Y, Y * (d:ℝ)⁻¹ := sum_le_sum fun d _ => by
      rw [← div_eq_mul_inv]; exact upto_card (by positivity)
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact p.harmonic hy

theorem Logs.weighted_tau (p : Logs X Z) (hy : Y ≤ 2*X) (hy' : 0 ≤ Y) :
    ∑ d ∈ upto Y, (d.divisors.card:ℝ)/d ≤ Z^2 := by
  have hz := p.pos
  calc
    _ = ∑ n ∈ upto Y, ∑ _ ∈ n.divisors, (n:ℝ)⁻¹ := by simp [div_eq_mul_inv]
    _ = ∑ d ∈ upto Y, (d:ℝ)⁻¹ * ∑ m ∈ upto (Y/d), (m:ℝ)⁻¹ := by
      rw [split_factors hy']; simp_rw [Nat.cast_mul,mul_inv, mul_sum]
    _ ≤ ∑ d ∈ upto Y, (d:ℝ)⁻¹ * Z := sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (p.harmonic ((div_le_self hy'
        (by exact_mod_cast upto_pos hd)).trans hy)) (by positivity)
    _ ≤ _ := by rw [← sum_mul,sq]; gcongr; exact p.harmonic hy

theorem Logs.phi (p : Logs X Z) (hq : 0 < q) (hb : (q:ℝ) ≤ 2*X) :
    (q:ℝ)/q.totient ≤ Z^2 := by
  have ht := Nat.totient_pos.mpr hq
  calc
    _ = ∑ d ∈ q.divisors, ((q/d).totient:ℝ)/q.totient := by
      rw [← sum_div,← Nat.cast_sum,Nat.sum_div_divisors q Nat.totient,Nat.sum_totient]
    _ ≤ ∑ d ∈ q.divisors, (d.divisors.card:ℝ)/d := by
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
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (divisor_subset_upto (by positivity : 0 ≤ (q:ℝ)) le_rfl)
      (fun _ _ _ => by positivity)).trans (p.weighted_tau hb (by positivity))
