module

public import FreeNumerator.UnitBoth

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open Real

abbrev ChoiceK := ℕ × Finset ℕ

namespace Maximum
variable {q a : ℕ} {N Q D X L : ℝ} {β : ℕ → ℂ} {I : Finset ℕ} {p : ℕ → Prop}

def allowed (N : ℝ) (q : ℕ) (p : ℕ → Prop) : Finset ChoiceK :=
  (range q ×ˢ (box N).powerset).filter fun z => p z.1 ∧ Segment N z.2

def value (β : ℕ → ℂ) (q : ℕ) (z : ChoiceK) := ‖Ksum β q z.1 z.2‖

def pick (β : ℕ → ℂ) (N : ℝ) (q : ℕ) (p : ℕ → Prop) : ChoiceK :=
  if h : (allowed N q p).Nonempty then
    ((allowed N q p).exists_max_image (value β q) h).choose else (1,∅)

def peak (β : ℕ → ℂ) (N : ℝ) (q : ℕ) (p : ℕ → Prop) := value β q (pick β N q p)

theorem mem_allowed {z : ChoiceK} :
    z ∈ allowed N q p ↔ z.1 < q ∧ p z.1 ∧ Segment N z.2 := by
  rw [allowed,mem_filter,mem_product,mem_powerset,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2.sub⟩,h.2⟩⟩

theorem maximal (β : ℕ → ℂ) (h : (allowed N q p).Nonempty) :
    pick β N q p ∈ allowed N q p ∧ ∀ z ∈ allowed N q p, value β q z ≤ peak β N q p := by
  unfold peak pick
  rw [dite_eq_left h]
  exact ((allowed N q p).exists_max_image (value β q) h).choose_spec

theorem bound (β : ℕ → ℂ) (ha : a < q) (hp : p a) (hi : Segment N I) :
    ‖Ksum β q a I‖ ≤ peak β N q p := by
  have hh : (a,I) ∈ allowed N q p := (mem_allowed (z := (a,I)) (N := N) (q := q) (p := p)).mpr ⟨ha,hp,hi⟩
  change value β q (a,I) ≤ _
  exact (maximal (q := q) (p := p) (N := N) β ⟨(a,I),hh⟩).2 (a,I) hh

theorem no_terms (h : ¬(allowed N q p).Nonempty) : peak β N q p = 0 := by
  simp [peak,pick,h,value,Ksum]

theorem nonneg (β : ℕ → ℂ) (N : ℝ) (q : ℕ) (p : ℕ → Prop) : 0 ≤ peak β N q p :=
  norm_nonneg _

theorem cases (β : ℕ → ℂ) (N : ℝ) (q : ℕ) (p : ℕ → Prop) :
    peak β N q p = 0 ∨ ∃ a : ℕ, a < q ∧ p a ∧
      ∃ I, Segment N I ∧ peak β N q p = ‖Ksum β q a I‖ := by
  by_cases h : (allowed N q p).Nonempty
  · have hh := mem_allowed.mp (maximal β h).1
    exact Or.inr ⟨_,hh.1,hh.2.1,_,hh.2.2,rfl⟩
  · exact Or.inl (no_terms h)

theorem pick_unit (β : ℕ → ℂ) (N : ℝ) (hq : 0 < q) :
    let k := pick β N q (·.Coprime q)
    k.1.Coprime q ∧ Segment N k.2 := by
  have ha : (allowed N q (·.Coprime q)).Nonempty :=
    ⟨(1%q,∅),mem_allowed.mpr ⟨Nat.mod_lt _ hq,by simp [Nat.coprime_iff_gcd_eq_one],Segment.empty _⟩⟩
  exact (mem_allowed.mp (maximal β ha).1).2

end Maximum

def unitMax (β : ℕ → ℂ) (N : ℝ) (q : ℕ) := Maximum.peak β N q (·.Coprime q)

/-- The finite maximum in (2.1). An empty set of choices contributes zero. -/
def freeMax (β : ℕ → ℂ) (N D : ℝ) (q : ℕ) :=
  Maximum.peak β N q (fun a => D ≤ (denom q a : ℝ))

theorem unit_max {X L Q N : ℝ} (hL : Scale (X^80) L) (hx : 2 ≤ X)
    (hq : 0 < Q) (hn : 1 ≤ 2*N) (hqx : Q ≤ X) (hnx : N ≤ X) (β : ℕ → ℂ) :
    √(∑ q ∈ box Q, unitMax β N q ^ 2) ≤ L^9 * √(Q*N) * l2 (box N) β * freeRate Q N Q := by
  let k := fun q : ℕ => Maximum.pick β N q (·.Coprime q)
  exact unit_both (c := fun q => (k q).1) (I := fun q => (k q).2) hL hx hq hn hqx hnx
    (fun q hq => (Maximum.pick_unit β N (pos_box hq)).1)
    (fun q hq => (Maximum.pick_unit β N (pos_box hq)).2) β
