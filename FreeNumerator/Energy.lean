module

public import FreeNumerator.Pairs

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

namespace Axis
variable {ι : Type*} {s : Finset ι} {f : ι → Vec}
variable {P R : ℝ} {x : Vec} {p q : ℕ}

def bal (f : ι → Vec) (z : Quad ι) :=
  f z.1.1 + f z.1.2 = f z.2.1 + f z.2.2

lemma count_left {T : Finset (Quad ι)} {W : Finset (ι × ι)} {B : ℝ}
    (ht : ∀ z ∈ T, z.1 ∈ W ∧ z.2 ∈ plist s f (f z.1.1 + f z.1.2))
    (hw : ∀ i ∈ W, ((plist s f (f i.1 + f i.2)).card : ℝ) ≤ B) :
    (T.card : ℝ) ≤ (W.card : ℝ) * B := by
  refine count_fibers Prod.fst (fun i hi => (ht i hi).1) ?_
  intro i hi
  refine count_inj Prod.snd ?_ ?_ (hw i hi)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rw [← he]
    exact (ht j hj).2
  · exact fun z hz w hw e => Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e

/-- Additive energy of points supported at individual primes, with arbitrary multiplicity
at the origin. A sum has support of size zero, one or two. -/
theorem energy (h : Sparse s f P R) :
    (((quads s).filter (bal f)).card : ℝ) ≤
      (P*P + (s.card : ℝ)*R)^2 +
      ((P*s.card + (s.card : ℝ)*P)*(P*R + P*R) +
        ((s.card : ℝ)*(s.card : ℝ))*(R*R+R*R)) := by
  have hp := pnn h
  have hr := rnn h
  refine count_or (fun z : Quad ι => f z.1.1 + f z.1.2 = 0) ?_ ?_
  · rw [sq]
    refine count_pair ?_ (m_zero h) (m_zero h)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact ⟨mem_filter.mpr ⟨hi,hz'⟩,mem_filter.mpr ⟨hj,Eq.trans (Eq.symm e) hz'⟩⟩
  refine count_or (fun z : Quad ι => thin (f z.1.1 + f z.1.2)) ?_ ?_
  · let W := (s ×ˢ s).filter fun z => f z.1 + f z.2 ≠ 0 ∧ thin (f z.1 + f z.2)
    have hc : (W.card : ℝ) ≤ P*s.card + (s.card : ℝ)*P :=
      (Nat.cast_le.mpr <| card_le_card fun z hz =>
        mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩).trans (line_pairs h)
    refine le_trans (count_left (f := f) (s := s) (W := W) ?_ ?_)
      (mul_le_mul_of_nonneg_right hc (by positivity))
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hz,hne⟩ := mem_filter.mp hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      exact ⟨mem_filter.mpr ⟨hi,hne,he⟩,mem_filter.mpr ⟨hj,Eq.symm e⟩⟩
    · intro i hi
      obtain ⟨_,hne,ht⟩ := mem_filter.mp hi
      obtain ⟨p,hp⟩ := some_pt hne
      exact m_line h (tooth ht hp) hp
  · let W := (s ×ˢ s).filter fun z => ¬thin (f z.1 + f z.2)
    have hc : (W.card : ℝ) ≤ (s.card : ℝ)*s.card := by
      have hh : W.card ≤ (s ×ˢ s).card := card_filter_le ..
      rw [card_product] at hh
      exact_mod_cast hh
    refine le_trans (count_left (f := f) (s := s) (W := W) ?_ ?_)
      (mul_le_mul_of_nonneg_right hc (by positivity))
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hz,e⟩ := mem_filter.mp (mem_filter.mp hz).1
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      exact ⟨mem_filter.mpr ⟨hi,he⟩,mem_filter.mpr ⟨hj,Eq.symm e⟩⟩
    · intro i hi
      have ht := (mem_filter.mp hi).2
      unfold thin at ht
      push Not at ht
      obtain ⟨p,hp,q,hq,hne⟩ := ht
      exact m_two h hp hq hne.symm

/-- The fourth moment uses only the prime support and per-prime multiplicity. -/
theorem energy_bound {U H D : ℝ} (h : Sparse s f (H*D) D)
    (hu : 0 ≤ H) (hu' : H ≤ U) (hd : 0 ≤ D)
    (hc : (s.card : ℝ) ≤ U * H * D) :
    (((quads s).filter (bal f)).card : ℝ) ≤ 10 * U^2 * H^2 * D^4 := by
  have hu0 := hu.trans hu'
  have ha : H*D*(H*D) + (s.card : ℝ)*D ≤ 2 * U * H * D^2 := by
    calc
      _ ≤ H*D*(U*D) + U*H*D*D := by gcongr
      _ = _ := by ring
  refine (energy h).trans ?_
  calc
    _ ≤ (2*U*H*D^2)^2 +
        ((H*D*(U*H*D)+U*H*D*(H*D))*(H*D*D+H*D*D) +
          (U*H*D*(U*H*D))*(D*D+D*D)) := by gcongr
    _ = 6 * U^2 * H^2 * D^4 + 4 * U * H^3 * D^4 := by ring
    _ ≤ 6 * U^2 * H^2 * D^4 + 4 * U * (U * H^2) * D^4 := by
      rw [pow_succ H 2, mul_comm U (H^2)]
      gcongr
    _ = _ := by ring
