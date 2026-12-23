module

public import FreeNumerator.Expansion

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real
variable {q k : ℕ} {D : ℝ}

/-- Once the modulus is prime and exceeds the cutoff, every
nonzero frequency is in the additive tail. -/
theorem prime_tail (hp : q.Prime) (hd : D < q) (hk : k ∈ range q) (hne : k ≠ 0) :
    k ∈ highSet D q := by
  have hc := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (mem_range.mp hk))
  exact mem_filter.mpr ⟨hk,by simpa only [denom,hc.gcd_eq_one,Nat.div_one] using hd⟩

/-- At these primes the local term vanishes for every frequency,
even without a separation condition on the local window. -/
theorem local_prime (hp : q.Prime) (hd : D < q) (M ξ : ℝ) (c m n : ℕ) :
    localCoeff M D ξ q c m n = 0 := by
  have hz (x : ZMod 1) : x = 0 := Subsingleton.elim _ _
  rw [localCoeff]
  suffices ∀ k ∈ localIndices M D ξ q, centered q c k n = 0 from
    (congrArg ((q:ℂ)⁻¹ * ·) (sum_eq_zero fun k hk => by rw [this k hk,mul_zero])).trans
      (mul_zero _)
  intro k hk
  obtain ⟨hl,hd',_⟩ := mem_filter.mp hk
  have he : k = 0 := by
    by_contra h
    exact (not_lt_of_ge hd') (mem_filter.mp (prime_tail hp hd hl h)).2
  subst k
  by_cases hn : n.Coprime q
  · rw [centered_reduced hp.pos hn]
    have hd0 : denom q 0 = 1 := by rw [denom,Nat.gcd_zero_right,Nat.div_self hp.pos]
    rw [hd0]
    simp [hz,average]
  · simp [centered,recPhase,hn]
