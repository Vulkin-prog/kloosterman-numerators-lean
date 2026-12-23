module

public import FreeNumerator.Counting

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

abbrev Vec := (p : ℕ) → ZMod p

/-- Two ordered pairs, as in the expansion of a fourth moment. -/
abbrev Quad (α : Type*) := (α × α) × (α × α)

def quads {α : Type*} (s : Finset α) : Finset (Quad α) :=
  (s ×ˢ s) ×ˢ (s ×ˢ s)

theorem mem_quads {α : Type*} {s : Finset α} {x : Quad α} :
    x ∈ quads s ↔ (x.1.1 ∈ s ∧ x.1.2 ∈ s) ∧ (x.2.1 ∈ s ∧ x.2.2 ∈ s) := by
  simp only [quads,mem_product]

namespace Axis
variable {ι : Type*} {s : Finset ι} {f : ι → Vec}
variable {P R : ℝ} {x : Vec} {p q : ℕ}

/-- Only one prime may contribute a nonzero residue. -/
def thin (x : Vec) : Prop := ∀ p : ℕ, x p ≠ 0 → ∀ q : ℕ, x q ≠ 0 → p = q

def line (p : ℕ) (x : Vec) : Prop := ∀ q, q ≠ p → x q = 0

def fib (s : Finset ι) (f : ι → Vec) (p : ℕ) (a : ZMod p) :=
  s.filter (fun i => f i p = a)

def plist (s : Finset ι) (f : ι → Vec) (x : Vec) :=
  (s ×ˢ s).filter fun z => f z.1 + f z.2 = x

def onLine (s : Finset ι) (f : ι → Vec) (p : ℕ) :=
  s.filter fun i => line p (f i)

def emptyPt (s : Finset ι) (f : ι → Vec) :=
  s.filter fun i => f i = 0

structure Sparse (s : Finset ι) (f : ι → Vec) (P R : ℝ) : Prop where
  thin' : ∀ i ∈ s, thin (f i)
  lines : ∀ p, ((onLine s f p).card : ℝ) ≤ P
  fibers : ∀ p (a : ZMod p), a ≠ 0 → ((fib s f p a).card : ℝ) ≤ R

theorem tooth {x : Vec} (h : thin x) (hx : x p ≠ 0) : line p x :=
  fun _ hq => by_contra fun hn => hq (h _ hn _ hx)

lemma some_pt (hx : x ≠ 0) : ∃ p, x p ≠ 0 := by
  by_contra! h
  exact hx (funext h)

lemma thin_zero : thin 0 := by simp [thin]

variable (h : Sparse s f P R)
include h

theorem pnn : 0 ≤ P := le_trans (Nat.cast_nonneg _) (h.lines 1)

theorem rnn : 0 ≤ R := le_trans (Nat.cast_nonneg _) (h.fibers 2 1 one_ne_zero)

theorem zeros : ((emptyPt s f).card : ℝ) ≤ P := by
  refine le_trans (Nat.cast_le.mpr <| card_le_card ?_) (h.lines 1)
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, by simp [(mem_filter.mp hi).2,line]⟩

theorem fixed_pt (hy : x ≠ 0) {t : Finset ι} (ht : ∀ i ∈ t, i ∈ s ∧ f i = x) :
    (t.card : ℝ) ≤ R := by
  obtain ⟨p,hp⟩ := some_pt hy
  refine le_trans (Nat.cast_le.mpr <| card_le_card ?_) (h.fibers p _ hp)
  exact fun i hi => mem_filter.mpr ⟨(ht i hi).1,by rw [(ht i hi).2]⟩

theorem m_zero : ((plist s f 0).card : ℝ) ≤ P*P + (s.card : ℝ) * R := by
  apply count_or (fun z : ι × ι => f z.1 = 0)
  · refine count_pair (s := emptyPt s f) (t := emptyPt s f) ?_ (zeros h) (zeros h)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    rw [he, zero_add] at hs
    exact ⟨mem_filter.mpr ⟨(mem_product.mp hz).1,he⟩,mem_filter.mpr ⟨(mem_product.mp hz).2,hs⟩⟩
  · apply count_fibers (g := Prod.fst)
    · exact fun z hz => (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    intro i hi
    by_cases hz : f i = 0
    · have he : ((plist s f 0).filter fun z => ¬f z.1 = 0 ∧ z.1 = i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z h
        obtain ⟨_,hne,he⟩ := mem_filter.mp h
        exact hne (by rw [he,hz])
      simp only [filter_filter,he,card_empty,Nat.cast_zero]
      exact rnn h
    obtain ⟨p,hp⟩ := some_pt hz
    refine count_inj Prod.snd ?_ ?_ (h.fibers p _ (neg_ne_zero.mpr hp))
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hz,hs⟩ := mem_filter.mp (mem_filter.mp hz).1
      rw [he,add_comm] at hs
      exact mem_filter.mpr ⟨(mem_product.mp hz).2,by rw [eq_neg_of_add_eq_zero_left hs]; rfl⟩
    · exact fun z hz w hw e => Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e

theorem m_line (hx : line p x) (hp : x p ≠ 0) :
    ((plist s f x).card : ℝ) ≤ P*R + P*R := by
  have aux {r : Finset (ι × ι)}
      (hr : ∀ z ∈ r, z ∈ plist s f x ∧ f z.1 p ≠ 0) : (r.card : ℝ) ≤ P*R := by
    refine count_fibers_le Prod.snd ?_ (h.lines p) (rnn h) ?_
    · intro z hz
      obtain ⟨hz,hz'⟩ := hr z hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      refine mem_filter.mpr ⟨hj,fun q hq => ?_⟩
      have hh := congrFun e q
      simpa only [Pi.add_apply, tooth (h.thin' _ hi) hz' q hq, zero_add,hx q hq] using hh
    · intro i hi
      let T := r.filter (fun z => z.2 = i)
      rcases T.eq_empty_or_nonempty with ht|⟨w,hw⟩
      · change (T.card : ℝ) ≤ R
        simpa [ht] using rnn h
      obtain ⟨hw,hwi⟩ := mem_filter.mp hw
      obtain ⟨hw,hw'⟩ := hr w hw
      refine count_inj Prod.fst ?_ ?_ (h.fibers p _ hw')
      · intro z hz
        obtain ⟨hz,hzi⟩ := mem_filter.mp hz
        obtain ⟨hz,hz'⟩ := hr z hz
        obtain ⟨hz,e⟩ := mem_filter.mp hz
        have ew := (mem_filter.mp hw).2
        rw [hzi] at e
        rw [hwi] at ew
        exact mem_filter.mpr ⟨(mem_product.mp hz).1,congrFun (add_right_cancel (e.trans ew.symm)) p⟩
      · exact fun z hz w hw e => Prod.ext e ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  apply count_or (fun z : ι × ι => f z.1 p ≠ 0)
  · exact aux (fun z hz => mem_filter.mp hz)
  · let T := (plist s f x).filter (fun z => ¬f z.1 p ≠ 0)
    refine count_inj Prod.swap (fun z hz => mem_image_of_mem Prod.swap hz)
      (fun z _ w _ e => Prod.swap_injective e) (aux (r := T.image Prod.swap) ?_)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    obtain ⟨hi,hj⟩ := mem_product.mp hw
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,(add_comm _ _).trans e⟩,?_⟩
    intro he
    have ep := congrFun e p
    have hz : f w.1 p = 0 := not_not.mp hw'
    change f w.2 p = 0 at he
    simp [he,hz] at ep
    exact hp ep.symm

theorem m_two (hp : x p ≠ 0) (hq : x q ≠ 0) (hne : q ≠ p) :
    ((plist s f x).card : ℝ) ≤ R*R + R*R := by
  have aux (a b : ι) (ha : a ∈ s) (hb : b ∈ s)
      (he : f a + f b = x) (hpa : f a p ≠ 0) :
      a ∈ fib s f p (x p) ∧ b ∈ fib s f q (x q) := by
    have ht := tooth (h.thin' _ ha) hpa q hne
    have eq := congrFun he q
    simp only [Pi.add_apply,ht,zero_add] at eq
    have hp' := tooth (h.thin' _ hb) (eq.symm ▸ hq : f b q ≠ 0) p hne.symm
    have ep := congrFun he p
    simp only [Pi.add_apply,hp',add_zero] at ep
    exact ⟨mem_filter.mpr ⟨ha,ep⟩,mem_filter.mpr ⟨hb,eq⟩⟩
  apply count_or (fun z : ι × ι => f z.1 p ≠ 0)
  · refine count_pair ?_ (h.fibers p _ hp) (h.fibers q _ hq)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    exact aux _ _ (mem_product.mp hz).1 (mem_product.mp hz).2 e he
  · refine count_pair ?_ (h.fibers q _ hq) (h.fibers p _ hp)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    have hh : f z.2 p ≠ 0 := by
      intro he'
      have ep := congrFun e p
      simp [not_not.mp he,he'] at ep
      exact hp ep.symm
    exact (aux _ _ (mem_product.mp hz).2 (mem_product.mp hz).1 ((add_comm _ _).trans e) hh).symm

theorem line_pairs :
    (((s ×ˢ s).filter fun z => thin (f z.1 + f z.2)).card : ℝ) ≤
      P * s.card + (s.card : ℝ) * P := by
  apply count_or (fun z : ι × ι => f z.1 = 0)
  · refine count_pair ?_ (zeros h) (le_refl (s.card : ℝ))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨mem_filter.mpr ⟨hi,he⟩,hj⟩
  apply count_fibers (g := Prod.fst)
  · exact fun z hz => (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  intro i hi
  by_cases h0 : f i = 0
  · refine le_trans (Nat.cast_le.mpr <| card_le_card_of_injOn Prod.snd ?_ ?_) (h.lines 0)
    · intro z hz
      obtain ⟨hz,hi'⟩ := mem_filter.mp hz
      exact False.elim ((mem_filter.mp hz).2 (by rw [hi',h0]))
    · exact fun z hz w hw e => Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e
  obtain ⟨p,hp⟩ := some_pt h0
  refine count_inj Prod.snd ?_ ?_ (h.lines p)
  · intro z hz
    obtain ⟨hz,hi'⟩ := mem_filter.mp hz
    obtain ⟨hz,hs⟩ := mem_filter.mp (mem_filter.mp hz).1
    rw [hi'] at hs
    have hj := (mem_product.mp hz).2
    refine mem_filter.mpr ⟨hj,fun q hq => ?_⟩
    by_contra hn
    have hiq := tooth (h.thin' i hi) hp _ hq
    have hjp := tooth (h.thin' _ hj) hn _ hq.symm
    exact hq (hs q (by simpa only [Pi.add_apply,hiq,zero_add] using hn)
      p (by simpa only [Pi.add_apply,hjp,add_zero] using hp))
  · exact fun z hz w hw e => Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e
