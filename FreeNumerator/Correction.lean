module

public import FreeNumerator.Nearby

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


def localIndices (M D ξ : ℝ) (q : ℕ) := (range q).filter fun k =>
  (denom q k:ℝ) ≤ D ∧ circ (ξ-(k:ℝ)/q) ≤ √D/M

def localCoeff (M D ξ : ℝ) (q c m n : ℕ) :=
  (q:ℂ)⁻¹ * ∑ k ∈ localIndices M D ξ q, conj (ray q k m)*centered q c k n

theorem mem_local (hq : 0 < q) :
    k ∈ localIndices M D ξ q ↔ k < q ∧ closeTo M D ξ (denom q k) (numer q k) := by
  rw [localIndices,mem_filter,mem_range,num_frac hq]
  exact ⟨fun h => ⟨h.1,num_unit h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem local_single (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) :
    localIndices M D ξ q = if d ∣ q then {liftNum q d v} else ∅ := by
  have he (k : ℕ) (hk : k ∈ localIndices M D ξ q) : k = liftNum q d v ∧ d ∣ q := by
    obtain ⟨rfl,rfl⟩ := close_unique hm hD hw h ((mem_local hq).mp hk).2
    exact ⟨(lift_num hq k).symm,den_dvd ..⟩
  ext k
  split
  · rename_i hd
    rw [mem_singleton]
    refine ⟨fun hk => (he k hk).1,?_⟩
    rintro rfl
    obtain ⟨ha,hb,hc⟩ := of_lift (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩) h.1
    rw [mem_local hq,hb,hc]
    exact ⟨ha,h⟩
  · rename_i hd; simp only [notMem_empty,iff_false]
    exact fun hk => hd (he k hk).2

theorem local_empty (hq : 0 < q) (h : ¬∃ d v, closeTo M D ξ d v ∧ d ∣ q) :
    localIndices M D ξ q = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hk =>
    h ⟨_,_,((mem_local hq).mp hk).2,den_dvd ..⟩

theorem centered_reduced (hq : 0 < q) (hn : n.Coprime q) (c k : ℕ) :
    centered q c k n = ch (denom q k) ((numer q k:ZMod (denom q k))*c*(n:ZMod (denom q k))⁻¹)
        - average (denom q k) := by
  rw [centered,recPhase,ite_eq_left hn,ite_eq_left hn,mul_comm (c:ZMod q),mul_assoc,
    reduce_ray hq,map_mul,map_natCast,inv_map _ (unit_nat hn),map_natCast,mul_assoc]

/-- The local term at a single pair, with the phase on the outer weight restored. -/
theorem local_explicit (hq : 0 < q) (hm : 0 < M) (hD : 0 < D) (hw : 2*D^2*√D < M)
    (h : closeTo M D ξ d v) (hd : d ∣ q) (c m n : ℕ) :
    phase (m*ξ)*localCoeff M D ξ q c m n =
      if n.Coprime q then (q:ℂ)⁻¹ * phase (m*(ξ-(v:ℝ)/d)) *
        (ch d ((v:ZMod d)*c*(n:ZMod d)⁻¹) - average d) else 0 := by
  obtain ⟨_,hb,hc⟩ := of_lift (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩) h.1
  rw [localCoeff,local_single hq hm hD hw h,ite_eq_left hd,sum_singleton]
  split
  · rename_i hn
    rw [centered_reduced hq hn,ray,num_frac hq,hb,hc,mul_sub (m:ℝ),phase_sub]; ring
  · rename_i hn; simp [centered,recPhase,hn]

theorem local_zero (hq : 0 < q) (hm : 0 < M) (hD : 1 ≤ D) (hw : 2*D^2*√D < M)
    (c m n : ℕ) : localCoeff M D 0 q c m n = 0 := by
  have h : closeTo M D 0 1 0 :=
    ⟨unit_iff.mpr (by simp),by simpa using hD,by simp [circ]; positivity⟩
  have he := local_explicit hq hm (zero_lt_one.trans_le hD) hw h (one_dvd q) c m n
  have hz (x : ZMod 1) : x = 0 := Subsingleton.elim _ _
  simpa [hz,average] using he
