module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import FreeNumerator.Seed
public import PrimeVariance.Character

/-! # Definitions for the distribution estimates

These are the definitions used by the proofs. The independent specification
repeats them with Mathlib alone and spells out the two definitions from
the preliminary checks and the prime variance library.
-/

open Finset Real
open scoped Classical ComplexConjugate

noncomputable section
@[expose] public section

/-! ## Dyadic intervals and discrepancy -/

namespace FreeNumerator
open PrimeVariance
variable {ι : Type*} {a q : ℕ}

/-- The additive character exp(2πix) on the real line. -/
def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))
/-- Natural numbers in the real interval (X, 2X]. -/
def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
/-- Positive integers up to the real endpoint X. -/
def upto (X : ℝ) := Ioc 0 ⌊X⌋₊
/-- Unnormalised Euclidean norm on a finite set. -/
def l2 (S : Finset ι) (f : ι → ℂ) := √(∑ i ∈ S, ‖f i‖^2)

/-- A consecutive subinterval of the dyad, possibly empty. -/
structure Segment (N : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ box N
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I

/-- Reduced class indicator minus the coprime average, for c coprime to q. -/
def delta (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) - (if t.Coprime q then (q.totient:ℂ)⁻¹ else 0)

/-- Sum over I in n and J in m with the common weight β on n. -/
def rectangle (β : ℕ → ℂ) (I J : Finset ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ J, f m n

/-- Either direction of monotonicity on the positive integers is allowed. -/
def Steady (h : ℕ → ℝ) :=
  MonotoneOn h (Set.Ioi 0) ∨ AntitoneOn h (Set.Ioi 0)

/-- The part of J at or below u. -/
def front (J : Finset ℕ) (u : ℝ) := J.filter fun m : ℕ => (m:ℝ) ≤ u
/-- A rectangle further restricted by m ≤ h(n). -/
def domain (β : ℕ → ℂ) (I J : Finset ℕ) (h : ℕ → ℝ) (g : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ front J (h n), g m n

/-- A rectangle further restricted by mn ≤ y. -/
def product (β : ℕ → ℂ) (I J : Finset ℕ) (y : ℝ) (g : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, β n * ∑ m ∈ J.filter (fun m : ℕ => (m:ℝ)*n ≤ y), g m n

/-- A class, a real frequency, an n interval and an m interval. -/
structure Trial where
  c : ℕ
  ξ : ℝ
  I : Finset ℕ
  J : Finset ℕ

/-- The class is reduced and the two intervals lie in their dyads. -/
structure Trial.Ok (w : Trial) (M N : ℝ) (q : ℕ) : Prop where
  cop : w.c.Coprime q
  first : Segment N w.I
  second : Segment M w.J

/-- The Euclidean norm over q in (Q, 2Q] multiplied by √Q. -/
def rms (Q : ℝ) (f : ℕ → ℂ) := √Q * l2 (box Q) f
/-- The same quadratic mean for real nonnegative data. -/
def measureQ (Q : ℝ) (f : ℕ → ℝ) := √(Q * ∑ q ∈ box Q, f q ^ 2)
/-- Supremum of the absolute value over all admissible choices at q. -/
def envelope (R : ℕ → ι → Prop) (f : ℕ → ι → ℂ) (q : ℕ) :=
  sSup {x : ℝ | ∃ w, R q w ∧ x = ‖f q w‖}

/-- Sum through Q₀ plus the supremum of the quadratic means for 1 ≤ Q ≤ Q₀. -/
def cumulative (Q₀ : ℝ) (f : ℕ → ℝ) :=
  (∑ q ∈ upto Q₀, f q) + sSup ((fun Q => measureQ Q f) '' Set.Icc 1 Q₀)

/-- Largest absolute untwisted discrepancy over classes and both subintervals. -/
def balancedMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (w : Trial) => w.Ok M N q)
    fun q w => rectangle β w.I w.J (fun m n => delta q w.c (m*n))

/-- The same maximum with an additional variable product cutoff. -/
def balancedProductMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × ℝ) => u.1.Ok M N q ∧ 0 ≤ u.2)
    fun q u => product β u.1.I u.1.J u.2 (fun m n => delta q u.1.c (m*n))

/-! ## The local term and the range of distribution -/

/-- Standard additive character modulo q. The value at modulus zero is unused. -/
def ch (q : ℕ) (u : ZMod q) : ℂ := if h : q = 0 then 1 else @ZMod.stdAddChar q ⟨h⟩ u
/-- The additive character modulo q at a times the inverse of n, extended by zero off the units. -/
def recPhase (q : ℕ) (a : ZMod q) (n : ℕ) :=
  if n.Coprime q then ch q (a*(n:ZMod q)⁻¹) else 0

/-- The reduced denominator q / gcd(q,a). -/
def denom (q a : ℕ) := q / q.gcd a
/-- Least nonnegative representatives of the units modulo d, including zero for d = 1. -/
def units (d : ℕ) := (range d).filter fun v => v.Coprime d
/-- Lift v/d to numerator qv/d when d divides q. -/
def liftNum (q d v : ℕ) := q / d * v
/-- Distance to the nearest integer. -/
def circ (x : ℝ) := |x - round x|
/-- A reduced fraction v/d in the local window about ξ modulo one. -/
def closeTo (M D ξ : ℝ) (d v : ℕ) : Prop :=
  v ∈ units d ∧ (d:ℝ) ≤ D ∧ circ (ξ-(v:ℝ)/d) ≤ √D/M

/-- Normalised Ramanujan sum μ(d)/φ(d). -/
def average (d : ℕ) := (ArithmeticFunction.moebius d : ℂ) / d.totient
/-- The additive phase at frequency k/q. -/
def ray (q k m : ℕ) := phase (m*((k:ℝ)/q))
/-- Inverse phase with its mean over the units removed. -/
def centered (q c k n : ℕ) :=
  recPhase q ((c:ZMod q)*k) n - if n.Coprime q then average (denom q k) else 0

/-- Frequencies of denominator at most D within √D/M of ξ modulo one. -/
def localIndices (M D ξ : ℝ) (q : ℕ) := (range q).filter fun k =>
  (denom q k:ℝ) ≤ D ∧ circ (ξ-(k:ℝ)/q) ≤ √D/M

/-- Local part of the additive expansion before multiplication by the twist. -/
def localCoeff (M D ξ : ℝ) (q c m n : ℕ) :=
  (q:ℂ)⁻¹ * ∑ k ∈ localIndices M D ξ q, conj (ray q k m)*centered q c k n

/-- Twisted discrepancy after subtraction of the local part. -/
def residual (M D ξ : ℝ) (q c m n : ℕ) :=
  phase (m*ξ)*(delta q c (m*n) - localCoeff M D ξ q c m n)

/-- Relative bound on the triangular range in Theorem 1.2(i). -/
def triRate (Q M N : ℝ) := (Q^69/(M^54*N^16))^(1/80:ℝ)
/-- The denominator cutoff X to the power 1/16. -/
def cutoff (X : ℝ) := X^(1/16:ℝ)
/-- Supremum of the corrected sum over reduced classes, phases and intervals. -/
def twistedMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (w : Trial) => w.Ok M N q) fun q w =>
    rectangle β w.I w.J (residual M (cutoff (M*N)) w.ξ q w.c)

/-- Corrected supremum including all product cutoffs. -/
def productMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × ℝ) => u.1.Ok M N q ∧ 0 ≤ u.2)
    fun q u => product β u.1.I u.1.J u.2 (residual M (cutoff (M*N)) u.1.ξ q u.1.c)

/-- Corrected supremum including all monotone upper boundaries. -/
def movingMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (u : Trial × (ℕ → ℝ)) => u.1.Ok M N q ∧ Steady u.2)
    fun q u => domain β u.1.I u.1.J u.2 (residual M (cutoff (M*N)) u.1.ξ q u.1.c)

/-- Exponent of the m length relative to MN. -/
def mu0 (M N : ℝ) := log M / log (M*N)
/-- Exponent of the level relative to MN. -/
def theta0 (M N Q : ℝ) := log Q / log (M*N)
/-- Critical level exponent at a given length exponent. -/
def endpoint (μ : ℝ) := (16+38*μ)/69
/-- Minimum of the four exponents controlling the rectangular estimate. -/
def margin (μ θ : ℝ) :=
  min (min ((16+38*μ-69*θ)/80) ((16*(1-μ)-15*θ)/80))
    (min ((76*μ-37)/78) ((1-μ)/34))

/-- Rectangular margin for the lengths M, N and level Q. -/
def omega0 (M N Q : ℝ) := margin (mu0 M N) (theta0 M N Q)

/-- Range for Theorem 1.2(ii), with ε = 0 also used in Section 11. -/
structure Distribution (M N Q ε : ℝ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  x : 16 ≤ M*N
  lo : 37/76+ε ≤ mu0 M N
  hi : mu0 M N ≤ 16/31
  level : Q ≤ (M*N)^(endpoint (mu0 M N)-ε)

/-! ## Free numerators and blocks of nearby frequencies -/

/-- Incomplete Kloosterman fraction sum with numerator b. -/
def Ksum (β : ℕ → ℂ) (q : ℕ) (b : ℤ) (I : Finset ℕ) :=
  ∑ n ∈ I, β n * recPhase q (b:ZMod q) n

/-- Supremum over residues with reduced denominator at least D and all subintervals. It is zero for an empty family. -/
def largeMax (β : ℕ → ℂ) (N D : ℝ) (q : ℕ) :=
  sSup {x : ℝ | ∃ b : ℕ, b < q ∧ D ≤ (denom q b:ℝ) ∧
    ∃ I, Segment N I ∧ x = ‖Ksum β q b I‖}

/-- First relative term after optimising the amplifier. -/
def primary (Q N : ℝ) := Q^(-(1/80:ℝ))*(Q/N)^(1/5:ℝ)
/-- Relative bound in Theorem 2.1, including the denominator loss. -/
def freeRate (Q N D : ℝ) := primary Q N + N^(-(1/34:ℝ)) + D^(-(1/2:ℝ))
/-- Greatest common divisor of a natural number and a signed integer. -/
def ng (a : ℕ) (j : ℤ) := Nat.gcd a j.natAbs

namespace List4

/-- Integer frequencies from zero through H. -/
def freqs (H : ℝ) := Finset.range (⌊H⌋₊+1)

end List4
open List4

/-- Unit multipliers, starting frequencies and inner weights, indexed by modulus. -/
structure Block where
  c : ℕ → ℕ
  k : ℕ → ℤ
  γ : ℕ → ℕ → ℂ

namespace Block

/-- Numerator at offset h. -/
def num (d : Block) (s h : ℕ) := (d.c s:ℤ)*(d.k s+h)

/-- Unit, boundedness and greatest common divisor support conditions. -/
structure Valid (d : Block) (Q H : ℝ) : Prop where
  cop : ∀ s ∈ box Q, (d.c s).Coprime s
  bounded : ∀ s ∈ box Q, ∀ h ∈ freqs H, ‖d.γ s h‖ ≤ 1
  support : ∀ s ∈ box Q, ∀ h ∈ freqs H, d.γ s h ≠ 0 → (ng s (d.k s+h):ℝ) ≤ H

end Block

/-- The full block sum with intervals depending on both indices. -/
def bilinear (Q H : ℝ) (d : Block) (I : ℕ → ℕ → Finset ℕ) (lam β : ℕ → ℂ) :=
  ∑ s ∈ box Q, lam s * ∑ h ∈ freqs H, d.γ s h * Ksum β s (d.num s h) (I s h)

/-- Diagonal term of the amplifier. -/
def gain₁ (Q N U : ℝ) := √((1+N/Q)/U)
/-- Second relative term in Proposition 2.2. -/
def gain₂ (Q N U H : ℝ) := (Q/(N*U*H^3))^(1/8:ℝ)
/-- Third relative term in Proposition 2.2. -/
def gain₃ (Q N U H : ℝ) := √(Q*U/N) * Q^(-(1/16:ℝ)) * H^(-(1/8:ℝ))
/-- Relative bound for the weighted frequency block. -/
def blockRate (Q N U H : ℝ) := gain₁ Q N U + gain₂ Q N U H + gain₃ Q N U H

/-! ## Root selection, coincidences and the fourth moment -/

end FreeNumerator

namespace FreeNumerator
open Numerators PrimeVariance List4
variable {ι : Type*} {a q : ℕ}

section
variable (S : Finset ι) (F G : ι → ℤ)

/-- Indices of forms vanishing at x modulo d. -/
def hits (x : ℤ) (d : ℕ) := S.filter fun i => (d : ℤ) ∣ F i * x + G i
/-- Indices with nonzero determinant against every removed index. -/
def others (E : Finset ι) :=
  S.filter fun j => ∀ i ∈ E, det F G i j ≠ 0

/-- An index with the most determinant-zero partners in T. -/
def bigRoot (T : Finset ι) (i : ι) : Prop :=
  i ∈ T ∧ ∀ j ∈ T, (T.filter fun k => det F G j k = 0).card ≤
    (T.filter fun k => det F G i k = 0).card

/-- Choose one such maximiser for each nonempty divisor test, allowing repeats. -/
def Selected (x : ℤ) (a : ℕ) (E : Finset ι) : Prop :=
  E ⊆ S ∧ E.card ≤ a.divisors.card ∧ ∀ d ∈ a.divisors,
  (hits S F G x d).Nonempty → ∃ k ∈ E, bigRoot F G (hits S F G x d) k

/-- Sum of the square roots of the greatest common divisors for the indicated indices. -/
def cost (x : ℤ) (a : ℕ) :=
  ∑ i ∈ S, √(ng a (F i * x + G i))

end

/-- An ordered pair of ordered pairs. -/
abbrev Quad (α : Type*) := (α × α) × (α × α)
/-- All ordered quadruples drawn from s, with repetition. -/
def quads {α : Type*} (s : Finset α) : Finset (Quad α) :=
  (s ×ˢ s) ×ˢ (s ×ˢ s)

/-- A triple consisting of a prime, a signed integer and a frequency. -/
structure Tr where
  v : ℕ
  r : ℤ
  h : ℕ
  deriving DecidableEq

/-- Four triples, with the second pair carrying negative signs. -/
abbrev List4 := Quad Tr

namespace List4

/-- Signed sum of f(t)/v with the four prime denominators cleared. -/
def form (f : Tr → ℤ) (w : List4) : ℤ :=
  f w.1.1 * w.1.2.v * w.2.1.v * w.2.2.v +
  f w.1.2 * w.1.1.v * w.2.1.v * w.2.2.v -
  f w.2.1 * w.1.1.v * w.1.2.v * w.2.2.v -
  f w.2.2 * w.1.1.v * w.1.2.v * w.2.1.v

/-- The cleared sum for f(t) = r. -/
def F := form Tr.r
/-- The cleared sum for f(t) = rh. -/
def G := form fun t => t.r * t.h
/-- Excludes a zero factor P + Dh at the chosen rational root. -/
def admiss (P D : ℤ) (t : Tr) : Prop := P + D * t.h ≠ 0

/-- The primes exceed H, the frequencies are at most H and the signed r divide nonzero J(v) and are prime to v. -/
structure Feasible (s : Finset Tr) (U H : ℝ) (J : ℕ → ℤ) : Prop where
  range : 1 ≤ H ∧ H ≤ U
  prime : ∀ t ∈ s, t.v.Prime
  large : ∀ t ∈ s, H < (t.v : ℝ)
  small : ∀ t ∈ s, (t.v : ℝ) ≤ 64*U
  freq : ∀ t ∈ s, (t.h : ℝ) ≤ H
  cop : ∀ t ∈ s, ¬(t.v : ℤ) ∣ t.r
  divides : ∀ t ∈ s, t.r ∣ J t.v ∧ J t.v ≠ 0

/-- Signed numerator r(k+h). -/
def num (k : ℤ) (t : Tr) := t.r * (k + (t.h:ℤ))
/-- Division by v in the residue ring, used for v prime to a. -/
def partsum (a : ℕ) (g : Tr → ℤ) (t : Tr) : ZMod a := (g t : ZMod a) * (t.v : ZMod a)⁻¹
/-- Additive character of c r(k+h)/(vb) modulo a. -/
def tone (a : ℕ) (k : ℤ) (c : ZMod a) (b : ℕ) (t : Tr) :=
  ch a (c * partsum a (num k) t * (b:ZMod a)⁻¹)

end List4

namespace Lin

/-- Candidate positive solution n of p = tb + rn. -/
def sol (p t : ℕ) (r : ℤ) (b : ℕ) := (((p : ℤ) - (t:ℤ)*b)/r).toNat

/-- The equation holds exactly with n in the dyad and coprime to w. -/
structure Fits (N : ℝ) (w p t : ℕ) (r : ℤ) (b : ℕ) : Prop where
  eq : (p : ℤ) - (t : ℤ)*b = r * sol p t r b
  range : sol p t r b ∈ box N
  cop : (sol p t r b).Coprime w

end Lin

/-- Common ranges and primality conditions on the triples in the polynomial. -/
structure Window (S : Finset Tr) (U H R : ℝ) : Prop where
  range : 1 ≤ H ∧ H ≤ U ∧ 1 ≤ R
  prime : ∀ t ∈ S, t.v.Prime
  large : ∀ t ∈ S, H < (t.v : ℝ)
  small : ∀ t ∈ S, (t.v : ℝ) ≤ 64*U
  freq : ∀ t ∈ S, (t.h : ℝ) ≤ H
  rad : ∀ t ∈ S, |(t.r : ℝ)| ≤ R
  nz : ∀ t ∈ S, t.r ≠ 0

/-- Row at modulus a, with length N, shared modulus w, equation p = dvb + rn, excluded divisor u, frequency k, unit c, mask and weights. -/
structure Row (a : ℕ) where
  N : ℝ
  w : ℕ
  p : ℕ
  d : ℕ
  u : ℕ
  k : ℤ
  c : ZMod a
  allow : Tr → Prop
  G : Tr → ℕ → ℂ

namespace Row
open Lin

/-- Candidate n at the second modulus b. -/
def n (r : Row a) (b : ℕ) (t : Tr) := sol r.p (r.d*t.v) t.r b
/-- Full support and coprimality test at b. -/
def ok (r : Row a) (b : ℕ) (t : Tr) : Prop :=
  r.allow t ∧ b.Coprime a ∧ b.Coprime r.w ∧ b.Coprime r.u ∧
  b.Coprime t.v ∧ Fits r.N r.w r.p (r.d*t.v) t.r b

/-- Shared part of the coefficient at the selected n. -/
def shared (r : Row a) (b : ℕ) (t : Tr) := r.G t (r.n b t)
/-- Coefficient of the frequency r, zero outside the support. -/
def entry (r : Row a) (b : ℕ) (t : Tr) : ℂ :=
  if r.ok b t then r.shared b t * tone a r.k r.c b t else 0

/-- Algebraic and size conditions on one row, including periodicity of the shared weight in n modulo w. -/
structure Valid (r : Row a) (S : Finset Tr) (H : ℝ) : Prop where
  wpos : 0 < r.w
  upos : 0 < r.u
  aw : r.w.Coprime a
  au : r.u.Coprime a
  unit : IsUnit r.c
  mod : ∀ t ∈ S, r.allow t → ∀ i j : ℕ, i ≡ j [MOD r.w] → r.G t i = r.G t j
  norm : ∀ t ∈ S, r.allow t → ∀ n ∈ box r.N, ‖r.G t n‖ ≤ 1
  nonzero : ∀ t ∈ S, t.r ≠ 0
  prime : ∀ t ∈ S, t.v.Prime
  rv : ∀ t ∈ S, r.allow t → t.r.natAbs.Coprime (r.d*t.v)
  ra : ∀ t ∈ S, r.allow t → t.r.natAbs.Coprime a
  va : ∀ t ∈ S, r.allow t → t.v.Coprime a
  support : ∀ t ∈ S, r.allow t → (ng a (r.k+t.h) : ℝ) ≤ H

end Row

/-- A row for each first modulus. -/
abbrev Rows := (a : ℕ) → Row a

/-- Joint height bounds, shared ranges and admissibility on the first dyad. -/
structure Batch (S : Finset Tr) (s : Finset ℕ) (rows : Rows)
    (X A B W U H R : ℝ) : Prop where
  win : Window S U H R
  base : 2 ≤ X
  apos : 0 < A
  bpos : 0 ≤ B
  wpos : 0 ≤ W
  amax : 2*A ≤ X
  vmax : 64*U ≤ X
  rmax : R ≤ X
  sub : s ⊆ box A
  valid : ∀ a ∈ s, (rows a).Valid S H
  w : ∀ a ∈ s, ((rows a).w : ℝ) ≤ W
  u : ∀ a ∈ s, ((rows a).u : ℝ) ≤ X
  n : ∀ a ∈ s, 0 ≤ (rows a).N ∧ 2*(rows a).N ≤ X

/-- Trigonometric polynomial with coefficient f(t) and integer frequency r. -/
def poly (S : Finset Tr) (f : Tr → ℂ) (x : ℝ) :=
  ∑ t ∈ S, f t * phase (t.r * x)

/-- Normalised fourth moment bound including diagonal and completed terms. -/
def term6 (A B W U H R : ℝ) :=
  U^2*H^2 + U^4*H^4*R^3 / √A * (1+W*A/B)

/-! ## Additive and multiplicative cutoffs -/

/-- Frequencies with reduced denominator strictly above D. -/
def highSet (D : ℝ) (q : ℕ) := (range q).filter fun k => D < (denom q k:ℝ)
/-- Contribution of these frequencies without subtracting any Ramanujan mean. -/
def upper (D : ℝ) (q c m n : ℕ) :=
  (q:ℂ)⁻¹ * ∑ k ∈ highSet D q, conj (ray q k m)*recPhase q ((c:ZMod q)*k) n

namespace Conduct
open DirichletCharacter

/-- Two intervals and a real upper boundary for each modulus. -/
structure Region where
  I : ℕ → Finset ℕ
  J : ℕ → Finset ℕ
  h : ℕ → ℕ → ℝ

/-- All intervals lie in the prescribed dyads and the boundaries are monotone. -/
structure Region.Ok (u : Region) (M N Q : ℝ) : Prop where
  first : ∀ q ∈ box Q, Segment N (u.I q)
  second : ∀ q ∈ box Q, Segment M (u.J q)
  steady : ∀ q ∈ box Q, Steady (u.h q)

/-- The m weights and classes indexed by q, and the common n weight. -/
structure Data where
  α : ℕ → ℕ → ℂ
  β : ℕ → ℂ
  c : ℕ → ℕ

/-- Reduced classes and normalised Euclidean norms at a single dyadic level. -/
structure Data.Ok (z : Data) (M N Q : ℝ) : Prop where
  cop : ∀ q ∈ box Q, (z.c q).Coprime q
  first : l2 (box N) z.β ≤ √N
  second : ∀ q ∈ box Q, l2 (box M) (z.α q) ≤ √M

/-- Character kernel at c and n. -/
def zeta (c n : ℕ) (χ : DC q) := conj (χ c) * χ n
/-- Class indicator with all characters of conductor at most F subtracted. -/
def chiDelta (F : ℝ) (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) -
    (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c t χ

/-- Convolution with the low conductors removed in the given region. -/
def Csum (z : Data) (u : Region) (F : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * chiDelta F q (z.c q) (m*n))

/-- Convolution with the additive tail in the same region. -/
def Hsum (z : Data) (u : Region) (D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * upper D q (z.c q) m n)

/-- A fixed multiple of the natural logarithm of twice X. -/
def logarithm (X : ℝ) := 2^21 * Real.log (2*X)
/-- Incomplete character sum of β over I. -/
def twistI (β : ℕ → ℂ) (I : Finset ℕ) (χ : DC q) : ℂ :=
  ∑ n ∈ I, β n * χ n

end Conduct

/-! ## Fourier weights and character tests -/

open MeasureTheory
open scoped ENNReal

/-- The real circle of period one. -/
abbrev Torus := AddCircle (1:ℝ)
/-- Complex Borel measures on this circle. -/
abbrev Charge := VectorMeasure Torus ℂ
/-- The m-th positive Fourier character. -/
def character (m : ℕ) (x : Torus) := AddCircle.fourier (m:ℤ) x
/-- A representing measure of total variation at most A is required on the m dyad. -/
def FourierNorm (M A : ℝ) (α : ℕ → ℂ) :=
  ∃ ν : Charge, IsFiniteMeasure ν.variation ∧ ν.variation.real Set.univ ≤ A ∧
    ∀ m ∈ box M, α m = ν.integral (character m) (ContinuousLinearMap.mul ℝ ℂ)

namespace Weights
open Conduct

/-- Trigonometric polynomial with Fourier coefficients α on the dyad and opposite signs in the exponent. -/
def density (M : ℝ) (α : ℕ → ℂ) (x : Torus) :=
  ∑ n ∈ box M, α n * conj (character n x)

/-- Rectangular exponent for false and moving boundary exponent for true. -/
def saving (movingCut : Bool) (ω : ℝ) := if movingCut then 40*ω/47 else ω

/-- The uniform hypotheses through twice the level, with the Fourier bound on the m weights. -/
structure Valid (mode : Bool) (M N Q₀ A : ℝ) (z : Data) (u : Region) : Prop where
  pos : 0 ≤ A
  cop : ∀ q ∈ upto (2*Q₀), (z.c q).Coprime q
  beta : l2 (box N) z.β ≤ √N
  alpha : ∀ q ∈ upto (2*Q₀), l2 (box M) (z.α q) ≤ √M
  first : ∀ q ∈ upto (2*Q₀), Segment N (u.I q)
  second : ∀ q ∈ upto (2*Q₀), Segment M (u.J q)
  steady : ∀ q ∈ upto (2*Q₀), Steady (u.h q)
  rect : mode = false → ∀ q ∈ upto (2*Q₀), u.h q = fun _ => 2*M
  fourier : ∀ q ∈ upto (2*Q₀), FourierNorm M A (z.α q)

/-- Sum and supremum of quadratic means of the conductor-corrected sums. -/
def cost (z : Data) (u : Region) (Q₀ F : ℝ) :=
  cumulative Q₀ (fun q => ‖Csum z u F q‖)

/-- Natural logarithm of twice X. -/
def ell (X : ℝ) := Real.log (2*X)
/-- Intermediate order of logarithmic saving used for restoration. -/
def order (B : ℝ) := 5*B+45
/-- Required relative error on each character test. -/
def accuracy (X B T : ℝ) := T / ell X ^ (3*order B)
/-- Exponent of the logarithm in the modulus range for these tests. -/
def moduli (B : ℝ) := 2*(B+10)+2*order B
/-- Uniform bound on all subintervals for all nonprincipal characters up to H, including imprimitive ones. -/
def SW (Y H t : ℝ) (α : ℕ → ℂ) :=
  ∀ (f : ℕ), 0 < f → (f:ℝ) ≤ H → ∀ ψ : DC f, ψ ≠ 1 →
    ∀ I : Finset ℕ, Segment Y I → ‖twistI α I ψ‖ ≤ t*Y

/-- For each modulus either the common sequence or that modulus’s own weight passes the character tests. -/
def smallTwists (z : Data) (M N Q₀ H t : ℝ) :=
  ∀ q ∈ upto (2*Q₀), SW N H t z.β ∨ SW M H t (z.α q)

/-- The m weight is a pure additive phase depending on q. -/
def pure (β : ℕ → ℂ) (c : ℕ → ℕ) (ξ : ℕ → ℝ) : Data :=
  ⟨fun q m => phase (m*ξ q),β,c⟩

/-- Bound for all reduced classes, phases and monotone regions after restoring the low conductors. -/
def PureBound (M N Q₀ : ℝ) (β : ℕ → ℂ) (B : ℝ) :=
  ∀ (c : ℕ → ℕ) (ξ : ℕ → ℝ) (u : Region),
    (∀ q ∈ upto (2*Q₀), (c q).Coprime q) →
    (∀ q ∈ upto (2*Q₀), Segment N (u.I q)) →
    (∀ q ∈ upto (2*Q₀), Segment M (u.J q)) →
    (∀ q ∈ upto (2*Q₀), Steady (u.h q)) →
    cost (pure β c ξ) u Q₀ 1 ≤ B

/-- Consecutive block of K complete periods of length q starting at a. -/
def run (a q K : ℕ) := Ico a (a+K*q)
/-- Number of periods used at scale M. -/
def periods (M : ℝ) (q : ℕ) := ⌊M/(q:ℝ)⌋₊
/-- Initial block of these periods in the m dyad. -/
def whole (M : ℝ) (q : ℕ) := run (⌊M⌋₊+1) q (periods M q)
/-- Single test at class one with the m interval restricted to complete periods. -/
def evaluated (M : ℝ) (q : ℕ) (I : Finset ℕ) (β α : ℕ → ℂ) :=
  rectangle β I (whole M q) (fun m n => α m * delta q 1 (m*n))

/-- Separate bounds on the single tests at rational frequencies k/q. -/
def Probes (M N Q₀ : ℝ) (β : ℕ → ℂ) (B : ℝ) :=
  ∀ q ∈ upto Q₀, ∀ I : Finset ℕ, Segment N I →
    ∀ k ∈ range q, ‖evaluated M q I β (ray q k)‖ ≤ B

/-- A choice of the lengths, level and common coefficient sequence. -/
structure Sample where
  M : ℝ
  N : ℝ
  Q₀ : ℝ
  β : ℕ → ℂ

/-- Siegel–Walfisz estimates with uniform constants on the indexed family. -/
def UniformSW (w : ι → Sample) :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, SW (w i).N (ell ((w i).M*(w i).N)^C)
      (D/ell ((w i).M*(w i).N)^A) (w i).β

/-- Every logarithmic saving for all pure phases, uniformly on the family. -/
def UniformPure (w : ι → Sample) :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, PureBound (w i).M (w i).N (w i).Q₀ (w i).β
      (D*((w i).M*(w i).N)/ell ((w i).M*(w i).N)^A)

/-- Every logarithmic saving for the smaller rational test family. -/
def UniformProbes (w : ι → Sample) :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, Probes (w i).M (w i).N (w i).Q₀ (w i).β
      (D*((w i).M*(w i).N)/ell ((w i).M*(w i).N)^A)

end Weights

/-! ## Selected terms of the Heath-Brown identity -/

/-- Indices for a dyadic cover extending to Y. -/
def levels (Y : ℝ) := range (⌊2*log Y⌋₊+2)
/-- Dyadic lower endpoints starting at one half. -/
def dyads (Y : ℝ) := (levels Y).image fun j => (2:ℝ)^j/2

namespace HB
variable {j : ℕ}

/-- Real arithmetic functions with Dirichlet convolution as multiplication. -/
abbrev Fn := ArithmeticFunction ℝ
/-- The constant one function on the positive integers. -/
abbrev ones : Fn := ArithmeticFunction.zeta
/-- The natural logarithm on the positive integers. -/
abbrev logWeight : Fn := ArithmeticFunction.log
/-- Möbius function truncated at real height z. -/
def muSmall (z : ℝ) : Fn := ⟨fun n => if (n:ℝ) ≤ z then ArithmeticFunction.moebius n else 0,
  by simp⟩

/-- Cutoff (2x) to the power 1/k. -/
def truncation (x : ℝ) (k : ℕ) := (2*x)^((k:ℝ)⁻¹)
/-- The convolution with j+1 Möbius, j constant and one logarithmic factor. -/
def row (z : ℝ) (j : ℕ) := muSmall z^(j+1) * ones^j * logWeight
/-- Signed binomial coefficient of row j, starting with j = 0. -/
def sign (k j : ℕ) := (-1:ℝ)^j * (k.choose (j+1):ℝ)
/-- Restriction to one dyadic interval. -/
def slice (M : ℝ) (f : Fn) : Fn :=
  ⟨fun n => if n ∈ box M then f n else 0, by simp⟩

/-- All assignments of dyadic endpoints to a given finite set of positions. -/
def grids (ι : Type*) [Fintype ι] (Y : ℝ) : Finset (ι → ℝ) :=
  Fintype.piFinset (fun _ => dyads Y)

/-- Positions of the j+1 truncated, j constant and one logarithmic factors. -/
abbrev Slot (j : ℕ) := (Fin (j+1) ⊕ Fin j) ⊕ Unit
/-- Lower dyadic endpoint at each position. -/
abbrev Pattern (j : ℕ) := Slot j → ℝ
/-- For each row a finite set of selected boxes. -/
abbrev Selection := (j : ℕ) → Finset (Pattern j)
/-- None indicates a truncated factor. The other cases are constant and logarithmic. -/
def kind : Slot j → Option Bool
  | .inl (.inl _) => none
  | .inl (.inr _) => some false
  | .inr _ => some true

/-- Constant for false and logarithmic for true. -/
def free (b : Bool) : Fn := if b then logWeight else ones
/-- Arithmetic function attached to a position before restriction. -/
def weight (z : ℝ) (s : Slot j) : Fn :=
  match kind s with
  | none => muSmall z
  | some b => free b

/-- Restriction of one factor to its assigned dyad. -/
def factor (z : ℝ) (w : Pattern j) (s : Slot j) : Fn := slice (w s) (weight z s)
/-- Dirichlet convolution of all factors in one box. -/
def piece (z : ℝ) (w : Pattern j) : Fn := ∏ s : Slot j, factor z w s
/-- A constant or logarithmic position has lower endpoint at least x to the power α. -/
def long (x α : ℝ) (w : Pattern j) :=
  ∃ (r : Slot j) (b : Bool), kind r = some b ∧ x^α ≤ w r

/-- Full finite dyadic cover for all inputs up to 2x. -/
def boxes (x : ℝ) : Selection := fun j => grids (Slot j) (2*x)
/-- Every selected box is in the cover and has a long free variable. -/
def Allowed (x α : ℝ) (k : ℕ) (S : Selection) :=
  ∀ j ∈ range k, S j ⊆ boxes x j ∧ ∀ w ∈ S j, long x α w

/-- Signed sum over the selected boxes, counting each box once. -/
def sequence (x : ℝ) (k : ℕ) (S : Selection) (n : ℕ) : ℝ :=
  ∑ j ∈ range k, sign k j * ∑ w ∈ S j, piece (truncation x k) w n

/-- Positive integers in (x, y] for x ≤ y ≤ 2x. -/
def window (x y : ℝ) := (box x).filter (fun ℓ : ℕ => (ℓ:ℝ) ≤ y)
/-- Error against the coprime mean for the selected sequence. -/
def discrepancy (x y : ℝ) (q c : ℕ) (f : ℕ → ℝ) :=
  ∑ ℓ ∈ window x y, (f ℓ:ℂ)*delta q c ℓ

/-- Reduced class and upper endpoint in [x, 2x]. -/
def admissible (x : ℝ) (q : ℕ) (u : ℕ × ℝ) :=
  u.1.Coprime q ∧ x ≤ u.2 ∧ u.2 ≤ 2*x

/-- Supremum of the absolute discrepancy over the two choices at q. -/
def maximum (x : ℝ) (a : ℕ → ℝ) :=
  envelope (admissible x) (fun q u => discrepancy x u.2 q u.1 a)

/-- Saving exponent from the four boundary terms. -/
def analyticRate (α θ : ℝ) :=
  min (min ((16+38*α-69*θ)/94) (40*(76*α-37)/(47*78)))
    (min ((16-31*θ)/110) (20*(1-θ)/819))

/-- Better of direct counting and the analytic estimate. -/
def rate (α θ : ℝ) := max (α-θ) (analyticRate α θ)
/-- Uniform power saving after summing through x to the power θ, for every allowed selection. -/
def Saving (k : ℕ) (α θ δ : ℝ) :=
  ∃ C x₀ : ℝ, 1 ≤ C ∧ 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ S : Selection,
    Allowed x α k S →
      ∑ q ∈ upto (x^θ), maximum x (sequence x k S) q ≤ C*x^(1-δ)

end HB
end FreeNumerator
