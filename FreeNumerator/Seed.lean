module

-- Rechecked for the present project on Lean 4.37.1. Original description follows the imports.
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
Finite calculations for "Kloosterman fractions with a free numerator and
convolutions in arbitrary residue classes".

Brice Pouly. CC BY 4.0. Produced with substantial assistance from
OpenAI Codex (GPT-6). Lean 4.35.0. Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
These statements concern specified finite or algebraic steps. In particular
the estimates for incomplete exponential sums and the distribution theorems
are not formalized here.
-/

@[expose] public section
namespace Numerators
open Finset

section Roots
variable {ι : Type*} (F G : ι → ℤ)

/-- For nonzero F values the determinant vanishes precisely for equal roots. -/
def det (i j : ι) : ℤ := F i * G j - F j * G i

theorem det_dvd {i j : ι} {d x : ℤ}
    (hi : d ∣ F i * x + G i) (hj : d ∣ F j * x + G j) :
    d ∣ det F G i j := by
  have hd := dvd_sub (dvd_mul_of_dvd_right hj (F i)) (dvd_mul_of_dvd_right hi (F j))
  convert hd using 1
  unfold det
  ring

/-- All indices of S share the divisibility. We remove one largest
zero-determinant class. The remaining cardinality squared is at most
the count of ordered pairs in S of nonzero determinant divisible by d.
Indices may encode repeated forms. -/
theorem remove_root (S : Finset ι) (d x : ℤ)
    (hs : S.Nonempty) (hdiv : ∀ i ∈ S, d ∣ F i * x + G i) :
    ∃ k ∈ S, ∀ T : Finset ι, T ⊆ S → (∀ j ∈ T, det F G k j ≠ 0) →
      T.card ^ 2 ≤
        ∑ i ∈ S, (S.filter fun j => det F G i j ≠ 0 ∧ d ∣ det F G i j).card := by
  let size := fun i => (S.filter fun j => det F G i j = 0).card
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image size hs
  refine ⟨k, hk, ?_⟩
  intro T hT hn
  have hpart (i : ι) :
      size i + (S.filter fun j => det F G i j ≠ 0).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun j => det F G i j = 0)
  have ht : T.card ≤ (S.filter fun j => det F G k j ≠ 0).card := by
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨hT hj, hn j hj⟩
  calc
    T.card ^ 2 = T.card * T.card := by ring
    _ ≤ S.card * T.card := Nat.mul_le_mul_right _ (card_le_card hT)
    _ = ∑ _i ∈ S, T.card := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h : T.card ≤ (S.filter fun j => det F G i j ≠ 0).card := by
        have h1 := hmax i hi
        have h2 := hpart k
        have h3 := hpart i
        omega
      refine h.trans (card_le_card ?_)
      intro j hj
      obtain ⟨hj, hne⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, hne, det_dvd F G (hdiv i hi) (hdiv j hj)⟩

end Roots

section Modular

/-- The first numerator after splitting s=s₀ a. Here
E=e₂ b v, j=e₁ u, t inverts n mod s, y inverts a n mod s₀ and
z inverts s₀ E mod a. The second phase follows by exchanging the two
copies and replacing r by -r, before complex conjugation. -/
theorem split_phase {s₀ a n E r j t y z l h k : ℤ}
    (hr : a*j-E=r*n) (ht : n*t=1+s₀*a*l)
    (hy : a*n*y=1+s₀*h) (hz : s₀*E*z=1+a*k) :
    s₀*a ∣ t+s₀*r*z-a*y := by
  let D := t+s₀*r*z-a*y
  have hm : n*D = s₀*(a*l+r*n*z-h) := by
    unfold D
    linear_combination ht - hy
  have ha : n*D = a*(s₀*l+s₀*j*z-k-n*y) := by
    unfold D
    linear_combination ht - s₀*z*hr - hz
  let M := a*l+r*n*z-h
  let A := s₀*l+s₀*j*z-k-n*y
  have hD : n*D = s₀*a*(M*n*y-A*h) := by
    linear_combination -n*D*hy + a*n*y*hm - s₀*h*ha
  refine ⟨t*(M*n*y-A*h)-l*D, ?_⟩
  change D = _
  linear_combination t*hD - D*ht

end Modular

/-- Exceptional root -h. This also covers a vanishing value k+h. -/
theorem exceptional_root (a k h F G : ℤ) (ha : a ≠ 0) (hG : G = h*F)
    (H : ℕ) (hg : Int.gcd a (k+h) ≤ H) :
    Int.gcd a (k*F+G) ≤ H * Int.gcd a F := by
  let x := k+h
  rw [hG, ← add_mul]
  have hdiv : Int.gcd a (x*F) ∣ Int.gcd a x * Int.gcd a F := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul, Int.gcd_eq_gcd_ab a x, Int.gcd_eq_gcd_ab a F]
    let r := Int.gcdA a x
    let s := Int.gcdB a x
    let t := Int.gcdA a F
    let u := Int.gcdB a F
    have hc : (a*r+x*s)*(a*t+F*u) =
        a*(a*r*t+r*F*u+x*s*t) + x*F*(s*u) := by ring
    rw [hc]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a (x*F)) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a (x*F)) _)
  exact (Nat.le_of_dvd (Nat.mul_pos (Int.gcd_pos_of_ne_zero_left x ha)
    (Int.gcd_pos_of_ne_zero_left F ha)) hdiv).trans (Nat.mul_le_mul_right _ hg)

section Powers

/-- Rational exponents relative to a common base. The factors distributed
in the second moment include the common prime parts s,t in descending
order and the gcd g. -/
theorem shared_primes (s t g q h : ℚ)
    (ht : 0 ≤ t) (hst : t ≤ s) (hg : 0 ≤ g) (hq : s ≤ q)
    (hh : h ≤ q/2) :
    let b := max (g+s-t) (s+h-q)
    b/4+(t-g)/4-(s+t)/2 ≤ 0 ∧
    b/4+s/8+3*t/4-(s+t)/2-5*g/4 ≤ 0 := by
  dsimp
  have hb : max (g+s-t) (s+h-q) ≤ g+s := max_le (by linarith) (by linarith)
  constructor
  · linarith
  · have hb' : max (g+s-t) (s+h-q) ≤ 5*g+3*s/2-t :=
      max_le (by linarith) (by linarith)
    linarith

/-- The two choices of amplifier in the estimate for unit numerators.
Here t=log_W(W/Y). -/
theorem single (t : ℚ) (ht : t ≤ 1/16) :
    let u := max (1/10-3*t/5) (1/16-t)
    let e := max (-1/80+t/5) (-1/32)
    0 ≤ u ∧ 0 ≤ u+t ∧
    (max 0 (-t)-u)/2 ≤ e ∧ (t-u)/8 ≤ e ∧ (t+u)/2-1/16 ≤ e := by
  dsimp
  have hu := le_max_left (1/10-3*t/5) (1/16-t)
  have hv := le_max_right (1/10-3*t/5) (1/16-t)
  have he := le_max_left (-1/80+t/5) (-1/32)
  have hf := le_max_right (-1/80+t/5) (-1/32)
  have h1 : max 0 (-t) ≤ max (1/10-3*t/5) (1/16-t) - 1/16 :=
    max_le (by linarith) (by linarith)
  have h2 : max (1/10-3*t/5) (1/16-t) ≤
      2 * max (-1/80+t/5) (-1/32) - t + 1/8 :=
    max_le (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Triangle for the block estimate, without assuming that T is at least one.
Here z,t,u,v are exponents of Z,T,U,U_* to base Q. -/
theorem triangle (t z : ℚ) (hz : 0 ≤ z)
    (h1 : 16*t+54*z ≤ 1) (h2 : 39*z-37*t ≤ 2) :
    let u := 1/10 - 3*t/5 - 2*z/5
    let v := min (min u (u+t)) (1/2)
    let e := (-1+16*t+54*z)/80
    z ≤ v ∧ 1/16 ≤ u ∧ u ≤ 49/370 ∧
    z+(max 0 (-t)-u)/2 ≤ e ∧ z+(max 0 t-v)/2 ≤ e ∧
    z+(t-u-3*z)/8 = e ∧ z+(t+u)/2-1/16-z/8 = e ∧
    -69/2960 ≤ e ∧ -(1-t)/34 ≤ -1/80+t/5 ∧
    z ≤ 1/38 ∧ 31/16 ≤ 2-t-z := by
  let u := 1/10 - 3*t/5 - 2*z/5
  let v := min (min u (u+t)) (1/2)
  let e := (-1+16*t+54*z)/80
  have h3 : z ≤ v := le_min (le_min (by unfold u; linarith)
    (by unfold u; linarith)) (by linarith)
  have h4 : max 0 (-t) ≤ 2*e-2*z+u :=
    max_le (by unfold u e; linarith) (by unfold u e; linarith)
  have h5 : 2*z-2*e+max 0 t ≤ v := by
    have hh : max 0 t ≤ u + 2*e - 2*z :=
      max_le (by unfold e u; linarith) (by unfold e u; linarith)
    have hhh : max 0 t ≤ u+t + 2*e - 2*z :=
      max_le (by unfold e u; linarith) (by unfold e u; linarith)
    exact le_min (le_min (by linarith) (by linarith))
      (by unfold u at *; linarith)
  unfold e u at h4
  unfold e v u at h5
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | ring1 | linarith

theorem levels (m ε : ℚ) (hm : m ≤ 16/31) :
    15*((16+38*m)/69-ε) ≤ 16*(1-m)-15*ε ∧
    ((16+38*(1/2))/69 : ℚ) = 35/69 ∧
    ((16+38*(37/76))/69 : ℚ) = 1/2 ∧
    ((35/69 : ℚ) - 1/2) = 1/138 :=
  ⟨by linarith, by norm_num, by norm_num, by norm_num⟩

/-- Margins for each rectangle used in a monotone domain. Here the
logarithms m,y,w,b are to base X, for M,Q_0,omega's power and K. -/
theorem shorter (m y w b : ℚ) (hm : 37/76 ≤ m)
    (hy : y ≤ (16+38*m)/69)
    (h1 : 80*w ≤ 16+38*m-69*y) (h2 : 80*w ≤ 16*(1-m)-15*y)
    (h3 : 78*w ≤ 76*m-37) (h4 : 34*w ≤ 1-m)
    (hb : 0 ≤ b) (hb' : b ≤ w) :
    m-b ≥ (37/39)*(1-m) ∧
    69*y ≤ 54*(m-b)+16*(1-m) ∧
    -b+(69*y-54*(m-b)-16*(1-m))/80 ≤ -w-13*b/40 ∧
    -b+(15*y-16*(1-m))/80 ≤ -w-13*b/40 ∧
    (37/39)*(1-m)-m ≤ -w-13*b/40 ∧
    53*w/40 < 1/32 ∧ y-m ≤ 1/76 ∧ w < 1/64 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
   by linarith, by linarith, by linarith⟩

/-- Balance the two terms at a moving boundary. -/
theorem boundary (w : ℚ) :
    let b := 40*w/47;
    -w+b/2-13*b/40 = -b ∧
    40/47 * ((35-69*(1/2))/80 : ℚ) = 1/188 ∧
    ((35-69*(1/2))/80 : ℚ) = 1/160 := by
  dsimp
  exact ⟨by ring, by norm_num, by norm_num⟩

theorem balanced_margin (y : ℚ) (hy : 1/2 ≤ y) :
    let w := (35-69*y)/80
    w ≤ (8-15*y)/80 ∧ w ≤ (76*(1/2)-37)/78 ∧ w ≤ (1/2)/34 ∧
    40*w/47 = (35-69*y)/94 := by
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

/-- The two pairs of cutoffs in the projection estimate. -/
theorem conductor_ranges (m y : ℚ) (hm : 37/76 ≤ m)
    (hm' : m ≤ 16/31) (hy : y ≤ (16+38*m)/69) :
    let b := max 0 (y-m)
    (b+1/64-1/16)/2 < -1/100 ∧
    (b+1/10-1/5)/2 < -1/100 ∧
    (b+1/16-(1-m))/2 < -1/100 ∧
    2/5 ≤ m ∧ 1/5 ≤ 1-m := by
  have hb : max 0 (y-m) ≤ 1/76 := max_le (by norm_num) (by linarith)
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Powers
end Numerators
