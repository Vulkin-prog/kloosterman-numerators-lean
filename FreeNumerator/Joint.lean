module

public import FreeNumerator.Holder

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4
namespace Sample
variable {ι : Type*} {s : Finset ℕ} {S : Finset Tr} {X A B W U H R L P Q : ℝ}
    {Y : ι → Rows} {Z : Finset ι}

def joint (A B W U H R T : ℝ) :=
  H^3*R*(A*B)^2*E A B H R*T*term6 A B W U H R

def sampled (s : Finset ℕ) (S : Finset Tr) (Y : ι → Rows) (B H : ℝ) (p q : ℕ → ℝ)
    (c : (b : ℕ) → ZMod b) (k : ℕ → ℤ) (z : ℕ → ℕ → ι) :=
  ∑ a ∈ s, ∑ b ∈ box B, p a * q b * inner S Y H a b (c b) (k b) (z b)

theorem weight_prod {s t : Finset ℕ} {p q : ℕ → ℝ}
    (hp : ∑ a ∈ s, p a ^ 2 ≤ P^2) (hq : ∑ b ∈ t, q b ^ 2 ≤ Q^2) :
    (∑ a ∈ s, ∑ b ∈ t, (p a*q b)^2)^2 ≤ (P*Q)^4 := by
  simp_rw [mul_pow (p _),← mul_sum,← sum_mul]
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,mul_pow P Q]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul hp hq (by positivity) (sq_nonneg _)) _

/-- Combination of (4.7)–(4.9) with Lemma 6.1, to the fourth power.
The second translation, unit and frequency choice have all disappeared. -/
theorem holder (hL : Scale (X^8) L) (hb : 0 < B) (hZ : Z.Nonempty)
    (h : ∀ i ∈ Z, Batch S s (Y i) X A B W U H R)
    {p q : ℕ → ℝ} (hp : ∑ a ∈ s, p a ^ 2 ≤ P^2) (hq : ∑ b ∈ box B, q b ^ 2 ≤ Q^2)
    (c : (b : ℕ) → ZMod b) (hc : ∀ b ∈ box B, IsUnit (c b))
    (k : ℕ → ℤ) (z : ℕ → ℕ → ι) (hz : ∀ b ∈ box B, ∀ i ∈ freqs H, z b i ∈ Z) :
    sampled s S Y B H p q c k z ^ 4 ≤ L^18 * (P*Q)^4 * joint A B W U H R Z.card := by
  obtain ⟨i,hi⟩ := hZ
  have hh := h i hi
  have hw := hh.win
  have ha := hh.apos; have hr := hw.rpos; have hH := hw.hpos; have hl := hL.pos
  have he := Eone ha.le hb.le hH.le hr.le
  have hf := term6_nn (U := U) (H := H) ha.le hb.le hh.wpos hr.le
  have hd := spacing hL ha hb hr hw.range.1 (hh.small.trans hh.xe) c hc
  have hd' := le_trans (sum_le_sum_of_subset_of_nonneg hh.sub
      (f := fun a => ∑ b ∈ box B, D B H R (c b) a)
      (fun a _ _ => sum_nonneg fun b _ => Dpos ..)) hd
  have hm := fourth_bound h hL hb
  have hn := weighted_four (s := s ×ˢ box B)
    (fun u => p u.1*q u.2)
    (fun u => inner S Y H u.1 u.2 (c u.2) (k u.2) (z u.2))
    (fun u => D B H R (c u.2) u.1)
    (fun u => allMoment Z S Y R u.1 u.2)
    (by positivity : 0 ≤ 928*H^3*R) (fun _ _ => Dpos ..) (fun _ _ => allMoment_nn ..)
    (fun u hu => inner_power hw (mem_product.mp hu).2 hb _ _ _ (hz _ (mem_product.mp hu).2))
  simp only [sum_product] at hn
  refine hn.trans ?_
  have hE : 0 < E A B H R := zero_lt_one.trans_le he
  have hnM : 0 ≤ ∑ a ∈ s, ∑ b ∈ box B, allMoment Z S Y R a b :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => allMoment_nn ..
  have hnD : 0 ≤ ∑ a ∈ s, ∑ b ∈ box B, D B H R (c b) a :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => Dpos ..
  refine (mul_le_mul (mul_le_mul (weight_prod hp hq) hd' hnD (by positivity))
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity) (by positivity)).trans ?_
  calc
    _ = L^17 * (48*928) * (P*Q)^4 * joint A B W U H R Z.card := by unfold joint; ring
    _ ≤ L^17 * L * (P*Q)^4 * joint A B W U H R Z.card := by
      have hJ : 0 ≤ joint A B W U H R Z.card := by unfold joint; positivity
      have h48 : 48*928 ≤ L := (by norm_num : (48:ℝ)*928 ≤ 2^20).trans hL.large
      gcongr
    _ = _ := by ring
