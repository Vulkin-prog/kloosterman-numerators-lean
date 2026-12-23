module

public import FreeNumerator.Profiles
public import FreeNumerator.Scale

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace List4
open Axis

variable {U H L : ℝ} {s : Finset Tr} {P D : ℤ}

def cuts (p : ℕ) (P D : ℤ) (j : ℕ) := insert p (D*(P+D*j)).natAbs.divisors

variable (h : Profiles s U H L)

include h

theorem mem_cuts {p : ℕ} (hd : D ≠ 0) {t : Tr} (ht : t ∈ onLine s (atPrime P D) p)
    (ht' : admiss P D t) : t.v ∈ cuts p P D t.h := by
  obtain ⟨ht,hl⟩ := mem_filter.mp ht
  apply mem_insert.mpr
  by_cases hv : t.v = p
  · exact Or.inl hv
  refine Or.inr (Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ?_,
    Int.natAbs_ne_zero.mpr (mul_ne_zero hd ht')⟩)
  by_cases hD : (t.v : ℤ) ∣ D
  · exact dvd_mul_of_dvd_left hD _
  have hp := h.prime t ht
  let : Fact t.v.Prime := ⟨hp⟩
  have he := hl _ hv
  simp only [atPrime, and_self, hD, not_false_eq_true, ite_true, val, Int.cast_mul] at he
  have hr : (t.r : ZMod t.v) ≠ 0 := by
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h.cop _ ht
  exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    ((mul_eq_zero.mp he).resolve_left hr)) _

theorem Profiles.sparse (hd : D ≠ 0) (ha : ∀ t ∈ s, admiss P D t)
    (ht : ∀ j ∈ freqs H, ((D*(P+D*j)).natAbs.divisors.card : ℝ) ≤ L) :
    Sparse s (atPrime P D) (H*(L^3*256)) (L^3*256) := by
  refine ⟨?_,?_,h.residue⟩
  · intro i _ p hp q hq
    have hh {p : ℕ} (h : atPrime P D i p ≠ 0) : i.v = p := by
      by_contra hn
      simp [atPrime,hn] at h
    exact (hh hp).symm.trans (hh hq)
  · intro p
    have ⟨hH,hu,hL⟩ := h.range
    have hl : 0 < L := by linarith
    have hh : 0 < H := by linarith
    refine le_trans (count_fibers_le Tr.h (t := freqs H) ?_ (card_freq hH)
      (by positivity : 0 ≤ (2*L)*(2*L)) ?_) ?_
    · exact fun t ht => (mem_freq hh.le).mpr (h.freq _ (mem_filter.mp ht).1)
    · intro j hj
      have hc : ((cuts p P D j).card : ℝ) ≤ 2*L := by
        have h1 := card_insert_le p (D*(P+D*j)).natAbs.divisors
        refine (Nat.cast_le.mpr h1).trans ?_
        rw [Nat.cast_add,Nat.cast_one]
        linarith [ht j hj]
      refine count_fibers_le Tr.v ?_ hc (by positivity) ?_
      · intro t h1
        obtain ⟨h2,e⟩ := mem_filter.mp h1
        rw [← e]
        exact mem_cuts h hd h2 (ha _ (mem_filter.mp h2).1)
      · intro v hv
        refine count_inj Tr.r ?_ ?_ (h.diffs v)
        · intro t h1
          obtain ⟨h1,e⟩ := mem_filter.mp h1
          exact choice_mem (mem_filter.mp (mem_filter.mp h1).1).1 e
        · intro t h1 u h2 er
          obtain ⟨h1,e⟩ := mem_filter.mp h1
          obtain ⟨h2,e'⟩ := mem_filter.mp h2
          exact tr_ext (e.trans e'.symm) er
            ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    · calc
        _ = H * (L^2 * 8) := by ring
        _ ≤ H*(L^3*256) := by
          apply mul_le_mul_of_nonneg_left _ hh.le
          exact mul_le_mul (pow_le_pow_right₀ hL (by decide : 2 ≤ 3)) (by norm_num)
            (by norm_num) (by positivity)

/-- Finite form of the root count, including arbitrary further restrictions on lists. -/
theorem root_count {T : Finset List4} (hd : D ≠ 0)
    (ht : ∀ j ∈ freqs H, ((D*(P+D*j)).natAbs.divisors.card : ℝ) ≤ L)
    (hs : T ⊆ quads (s.filter (admiss P D)))
    (he : ∀ w ∈ T, P * F w + D * G w = 0) :
    (T.card : ℝ) ≤ L^12 * U^2 * H^2 * 42949672960 := by
  let S := s.filter (admiss P D)
  have hh : Profiles S U H L := h.subset (filter_subset ..)
  have hv := hh.sparse hd (fun t ht => (mem_filter.mp ht).2) ht
  obtain ⟨hH,hu,hL⟩ := h.range
  have hl : 0 < L := by linarith
  have h0 : 0 < H := by linarith
  have h1 : 0 < U := h0.trans_le hu
  have hcard := energy_bound hv h0.le hu (by positivity) hh.card
  have hsub : T ⊆ (quads S).filter (bal (atPrime P D)) :=
    fun w hw => mem_filter.mpr ⟨hs hw,orthogonal (hs hw) hh.prime (he _ hw)⟩
  refine ((Nat.cast_le.mpr (card_le_card hsub)).trans hcard).trans ?_
  ring_nf; exact le_rfl
