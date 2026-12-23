module

public import FreeNumerator.Offsets

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Bands
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {r : ℕ × Bool} {S : Finset ℕ}


theorem ng_eq_gcd {z : ℤ} (he : (z:ZMod q) = k) : ng q z = q.gcd k := by
  have hh (t : ℕ) (ht : t ∣ q) : t ∣ z.natAbs ↔ t ∣ k := by
    have hg := congrArg (castHom ht (ZMod t)) he
    rw [map_intCast,map_natCast] at hg
    rw [← Int.natCast_dvd,← intCast_zmod_eq_zero_iff_dvd,hg,← Int.cast_natCast,intCast_zmod_eq_zero_iff_dvd,Int.ofNat_dvd]
  exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((hh _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
        ((hh _ (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..)))

lemma shift_eq (hk : k ∈ strip q ξ S r) :
    ((round (q*ξ)+start r+spot q ξ k r:ℤ):ZMod q) = k := by
  rw [add_assoc,(spot_info hk).2,off_mod]

lemma factor_dvd (hk : k ∈ strip q ξ S r) :
    (q.gcd k:ℤ) ∣ round (q*ξ)+start r+spot q ξ k r :=
  (ng_eq_gcd (shift_eq hk)) ▸ ng_dvd q _

def sparse (q : ℕ) (ξ : ℝ) (S : Finset ℕ) (r : ℕ × Bool) :=
  (strip q ξ S r).filter fun k => width r < q.gcd k
def regular (q : ℕ) (ξ : ℝ) (S : Finset ℕ) (r : ℕ × Bool) :=
  (strip q ξ S r).filter fun k => q.gcd k ≤ width r

theorem sparse_card (hq : 0 < q) (hs : S ⊆ range q) (ξ : ℝ) (r : ℕ × Bool) :
    (sparse q ξ S r).card ≤ q.divisors.card := by
  refine card_le_card_of_injOn (Nat.gcd q)
    (fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩) ?_
  intro a ha b hb he
  obtain ⟨ha,hg⟩ := mem_filter.mp ha
  obtain ⟨hb,_⟩ := mem_filter.mp hb
  have hu := factor_dvd ha; have hv := factor_dvd hb
  rw [← he] at hv
  have hh := dvd_sub hu hv
  rw [add_sub_add_left_eq_sub] at hh
  have h1 := (spot_info ha).1; have h2 := (spot_info hb).1
  have : (spot q ξ a r:ℤ) - spot q ξ b r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by rw [Int.natAbs_natCast]; omega)
  exact spot_inj hs ha hb (by omega)

theorem split_strip {A : Type*} [AddCommMonoid A] (q : ℕ) (ξ : ℝ)
    (S : Finset ℕ) (r : ℕ × Bool) (f : ℕ → A) :
    ∑ k ∈ strip q ξ S r, f k =
      (∑ k ∈ sparse q ξ S r, f k) + ∑ k ∈ regular q ξ S r, f k := by
  simpa only [sparse,regular,not_lt] using
    (sum_filter_add_sum_filter_not (strip q ξ S r) (fun k => width r < q.gcd k) f).symm

theorem free_at (hq : 0 < q) (hc : c.Coprime q) (hk : k ∈ highSet D q) (hi : Segment N I)
    (β : ℕ → ℂ) : ‖Ksum β q ((c:ℤ)*k) I‖ ≤ freeMax β N D q := by
  let : NeZero q := ⟨hq.ne'⟩
  let z := (c:ZMod q)*k
  have he : z.val ≡ c*k [MOD q] :=
    (natCast_eq_natCast_iff ..).mp (by rw [natCast_zmod_val,Nat.cast_mul])
  have hd : denom q z.val = denom q k := by
    unfold denom; rw [Nat.gcd_comm q,he.gcd_eq,Nat.gcd_comm,hc.gcd_mul_left_cancel_right]
  have h : D ≤ (denom q z.val:ℝ) := hd.symm ▸ (mem_filter.mp hk).2.le
  refine le_trans ?_ (Maximum.bound (p := fun v => D ≤ (denom q v:ℝ)) β z.val_lt h hi)
  simp only [Ksum,Int.cast_mul,Int.cast_natCast,natCast_zmod_val,z,le_refl]
