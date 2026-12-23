module

public import FreeNumerator.Sparse
public import FreeNumerator.ProjectionError

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


/-- The four choices in a rectangular sum. No compatibility is imposed across q. -/
structure Trial where
  c : ℕ
  ξ : ℝ
  I : Finset ℕ
  J : Finset ℕ

structure Trial.Ok (w : Trial) (M N : ℝ) (q : ℕ) : Prop where
  cop : w.c.Coprime q
  first : Segment N w.I
  second : Segment M w.J

structure Family (Q M N P : ℝ) (z : ℕ → Trial) : Prop where
  ok : ∀ q ∈ box Q, (z q).Ok M N q
  short : ∀ q ∈ box Q, ((z q).J.card:ℝ) ≤ P

def rms (Q : ℝ) (f : ℕ → ℂ) := √Q * l2 (box Q) f

theorem rms_nn (Q : ℝ) (f : ℕ → ℂ) : 0 ≤ rms Q f := mul_nonneg (sqrt_nonneg _) (l2_nn ..)

theorem rms_sq (hq : 0 ≤ Q) (f : ℕ → ℂ) :
    rms Q f ^ 2 = Q * ∑ q ∈ box Q, ‖f q‖^2 := by rw [rms,mul_pow,sq_sqrt hq,l2_sq]

theorem rms_mono {f g : ℕ → ℂ} (h : ∀ q ∈ box Q, ‖f q‖ ≤ ‖g q‖) : rms Q f ≤ rms Q g :=
  mul_le_mul_of_nonneg_left (l2_mono h) (sqrt_nonneg _)

theorem rms_congr {f g : ℕ → ℂ} (h : ∀ q ∈ box Q, f q = g q) : rms Q f = rms Q g :=
  le_antisymm (rms_mono fun q hq => (congrArg norm (h q hq)).le)
    (rms_mono fun q hq => (congrArg norm (h q hq)).ge)

theorem rms_sum {ι : Type*} (Q : ℝ) (S : Finset ι) (f : ι → ℕ → ℂ) :
    rms Q (fun q => ∑ i ∈ S, f i q) ≤ ∑ i ∈ S, rms Q (f i) := by
  unfold rms; rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (l2_sum ..) (sqrt_nonneg _)

theorem rms_add (Q : ℝ) (f g : ℕ → ℂ) :
    rms Q (fun q => f q + g q) ≤ rms Q f + rms Q g := by
  unfold rms; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (l2_add ..) (sqrt_nonneg _)

theorem rms_point (Q : ℝ) (f g : ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ q ∈ box Q, ‖f q‖ ≤ a*‖g q‖) : rms Q f ≤ a*rms Q g :=
  (mul_le_mul_of_nonneg_left (l2_point _ _ _ ha h) (sqrt_nonneg _)).trans_eq (mul_left_comm ..)

theorem rms_const (hp : 0 ≤ Q) {B : ℝ} {f : ℕ → ℂ} (hb : 0 ≤ B)
    (h : ∀ q ∈ box Q, ‖f q‖ ≤ B) : rms Q f ≤ 2*Q*B := by
  refine (mul_le_mul_of_nonneg_left (l2_const _ _ h) (sqrt_nonneg _)).trans ?_
  rw [abs_of_nonneg hb,← mul_assoc,← sqrt_mul hp]
  exact mul_le_mul_of_nonneg_right ((sqrt_le_iff).mpr ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left (card_box hp) hp,sq_nonneg Q]⟩) hb

open Bands
def portion (β : ℕ → ℂ) (w : Trial) (q : ℕ) (S : Finset ℕ) :=
  ∑ k ∈ S, waveWeight q w.ξ w.J k * Ksum β q ((w.c:ℤ)*k) w.I

def middle (D : ℝ) (w : Trial) (q : ℕ) := central q w.ξ (highSet D q)
def few (D : ℝ) (w : Trial) (q : ℕ) (r : ℕ × Bool) := sparse q w.ξ (highSet D q) r
def many (D : ℝ) (w : Trial) (q : ℕ) (r : ℕ × Bool) := Bands.regular q w.ξ (highSet D q) r

theorem partition_high (hq : 0 < q) (hx : (q:ℝ) ≤ X) (β : ℕ → ℂ) (w : Trial) (D : ℝ) :
    rectangle β w.I w.J (pureUpper D w.ξ q w.c) =
      portion β w q (middle D w q) +
      ∑ r ∈ labels X, (portion β w q (few D w q r) + portion β w q (many D w q r)) := by
  rw [high_expansion,split_bands hq hx w.ξ]
  congr 1
  exact sum_congr rfl fun _ _ => split_strip ..
