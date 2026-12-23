module

public import FreeNumerator.Coherent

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



lemma lower_card (hr : 1/2 ≤ R) : R/2 ≤ ((box R).card:ℝ) := by
  have hp : 0 ≤ R := by linarith
  have hu : (1:ℕ) ≤ ⌊2*R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have he : 2*⌊R⌋₊ ≤ ⌊2*R⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le hp])
  have ha : R ≤ (⌊2*R⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one (2*R),(Nat.one_le_cast (α := ℝ)).mpr hu]
  rw [box,Nat.card_Ioc,Nat.cast_sub (by omega)]
  have he' : (2:ℝ)*⌊R⌋₊ ≤ ⌊2*R⌋₊ := by exact_mod_cast he
  linarith

variable {f : ℕ → ℝ}

theorem average_cs (hr : 1/2 ≤ R) (hq : 0 ≤ Q)
    (hf : ∀ k ∈ box R, 0 ≤ f k) (hm : ∀ k ∈ box R, Q/4 ≤ ratio k * f k) :
    R*Q/128 ≤ ∑ k ∈ box R, f k := by
  have hp : 0 < R := by linarith
  have hl := sum_sq_le_sum_mul_sum_of_sq_le_mul (box R)
    (f := ratio) (g := f) (r := fun _ => √(Q/4))
    (fun _ _ => by unfold ratio; positivity) hf
    (fun k hk => (sq_sqrt (by positivity)).le.trans (hm k hk))
  rw [sum_const,nsmul_eq_mul] at hl
  have hh := (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (lower_card hr) (sqrt_nonneg (Q/4))) 2).trans
    (hl.trans (mul_le_mul_of_nonneg_right (box_ratio hp.le) (sum_nonneg hf)))
  rw [mul_pow,sq_sqrt (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*R)
  linarith

theorem mean_square (hr : 1/2 ≤ R) (hq : 0 ≤ Q)
    (hf : ∀ k ∈ box R, 0 ≤ f k) (hm : ∀ k ∈ box R, Q/4 ≤ ratio k * f k) :
    R*Q^2/32768 ≤ ∑ k ∈ box R, f k^2 := by
  have hp : 0 < R := by linarith
  have hu := (pow_le_pow_left₀ (by positivity) (average_cs hr hq hf hm) 2).trans
    (sum_sq_bound.trans (mul_le_mul_of_nonneg_right (card_box hp.le) (by positivity)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  linarith

lemma multiple_sq (hd : 0 < d) (hq : 0 ≤ Q) (f : ℕ → ℝ) :
    ∑ k ∈ box (Q/d), f (k*d)^2 ≤ ∑ q ∈ box Q, f q^2 := by
  have hi : Function.Injective (fun k => k*d) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  refine sum_le_sum_of_injOn _ hi.injOn ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro i hi'
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi'
  rw [mul_comm]; exact (in_scaled hq hd).mp hk


lemma odds_count (hq : 2 ≤ Q) :
    (((box Q).filter (fun n => n.Coprime 2)).card:ℝ) ≤ Q := by
  let s := (box Q).filter (fun n => n.Coprime 2)
  have he (n : ℕ) (hn : n ∈ s) : n%2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (mem_filter.mp hn).2)
  have hs : Disjoint s (s.image Nat.succ) := by
    refine disjoint_left.mpr ?_
    intro n hn h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have := he m hm; have := he (m+1) hn
    omega
  have hh : s ∪ s.image Nat.succ ⊆ Ioc ⌊Q⌋₊ (⌊2*Q⌋₊+1) := by
    intro n hn
    rcases mem_union.mp hn with h | h
    · obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp h).1
      exact mem_Ioc.mpr ⟨h1,by omega⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hu := card_le_card hh
  rw [card_union_of_disjoint hs,card_image_of_injective _ Nat.succ_injective,Nat.card_Ioc] at hu
  have hp := Nat.floor_mono (show Q ≤ 2*Q by linarith)
  have hv : (s.card:ℝ)+s.card+⌊Q⌋₊ ≤ ⌊2*Q⌋₊+(1:ℝ) := by
    exact_mod_cast (show s.card+s.card+⌊Q⌋₊ ≤ ⌊2*Q⌋₊+1 by omega)
  change (s.card:ℝ) ≤ Q
  linarith [Nat.floor_le (show 0 ≤ 2*Q by linarith),Nat.lt_floor_add_one Q]

lemma coherent_norm (hq : 2 ≤ Q) (hj : 0 < j) : l2 (box Q) (coherent (2^j)) ≤ √Q := by
  apply sqrt_le_sqrt
  refine le_trans ?_ (odds_count hq)
  rw [← sum_boole]
  apply sum_le_sum
  intro n _
  rw [coherent,Complex.norm_conj,recPhase]
  by_cases hn : n.Coprime 2
  · rw [ite_eq_left hn,ite_eq_left ((Nat.coprime_pow_right_iff hj n 2).mpr hn),ch_norm,one_pow]
  rw [ite_eq_right hn,ite_eq_right (fun h => hn ((Nat.coprime_pow_right_iff hj n 2).mp h))]
  simp

