module

public import FreeNumerator.Counting
public import PrimeVariance.Phase
public import Mathlib.Data.ZMod.Units

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open PrimeVariance

variable {q d m : ℕ}

/-- The characters in the statement and the sampling library agree definitionally. -/
theorem phase_agrees (x : ℝ) : phase x = PrimeVariance.phase x := rfl

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y :=
  PrimeVariance.phase_add x y

theorem phase_ofReal (x : ℝ) : phase x = Complex.exp (↑(x * (2 * Real.pi)) * Complex.I) :=
  PrimeVariance.phase_ofReal x

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  PrimeVariance.phase_norm x

@[simp] theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) :=
  PrimeVariance.phase_neg x

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) :=
  PrimeVariance.phase_sub x y

@[simp] theorem phase_zero : phase 0 = 1 :=
  PrimeVariance.phase_zero

theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m * x) = phase x ^ m :=
  PrimeVariance.phase_nat_mul m x

theorem phase_eq_one {x : ℝ} : phase x = 1 ↔ ∃ k : ℤ, x = k :=
  PrimeVariance.phase_eq_one

theorem phase_std {q : ℕ} [NeZero q] (a : ℤ) :
    ZMod.stdAddChar (a : ZMod q) = phase (a / (q : ℝ)) :=
  PrimeVariance.phase_std a

def e (q : ℕ) (u : ℤ) := phase (u / (q : ℝ))

@[simp] theorem norm_e (q : ℕ) (u : ℤ) : ‖e q u‖ = 1 := phase_norm _

@[simp] theorem e_zero (q : ℕ) : e q 0 = 1 := by simp [e]

theorem e_add (q : ℕ) (u v : ℤ) : e q (u + v) = e q u * e q v := by
  rw [e,Int.cast_add,add_div,phase_add]; rfl

theorem e_mul_left {u v : ℤ} (q : ℕ) :
    e q u * e q v = e q (u+v) := (e_add ..).symm

@[simp] theorem e_neg (q : ℕ) (u : ℤ) : e q (-u) = conj (e q u) := by
  simp [e,neg_div]

theorem e_sub (q : ℕ) (u v : ℤ) : e q (u - v) = e q u * conj (e q v) := by
  rw [sub_eq_add_neg,e_add,e_neg]

theorem e_std (hq : 0 < q) (u : ℤ) :
    e q u = @ZMod.stdAddChar q ⟨hq.ne'⟩ (u : ZMod q) :=
  by let : NeZero q := ⟨hq.ne'⟩; exact (phase_std u).symm

theorem e_eq_of_mod (hq : 0 < q) {u v : ℤ} (h : (u : ZMod q) = v) :
    e q u = e q v := by rw [e_std hq,e_std hq,h]

theorem e_dvd (hq : 0 < q) {u v : ℤ} (h : (q : ℤ) ∣ u-v) :
    e q u = e q v := e_eq_of_mod hq (by
      rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h)

theorem e_reduce (hd : 0 < d) (u : ℤ) : e (d * q) (d * u) = e q u := by
  unfold e
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (d : ℝ) ≠ 0)]

theorem cast_char [NeZero q] [NeZero d] [NeZero (d*q)] (w : ZMod (d*q)) :
    ZMod.stdAddChar ((d : ZMod (d*q)) * w) =
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_left q d) (ZMod q) w) := by
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective w
  rw [map_intCast, ← Int.cast_natCast,← Int.cast_mul,← e_std (NeZero.pos _),
    ← e_std (NeZero.pos _),e_reduce (NeZero.pos _)]

theorem char_zero_iff [NeZero q] (a : ZMod q) : ZMod.stdAddChar a = 1 ↔ a = 0 :=
  ⟨fun h => ZMod.injective_stdAddChar (by rw [h,AddChar.map_zero_eq_one]),
    fun h => by rw [h,AddChar.map_zero_eq_one]⟩

theorem char_sub [NeZero q] (u v : ZMod q) :
    ZMod.stdAddChar (u - v) = ZMod.stdAddChar u * conj (ZMod.stdAddChar v) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
    Complex.inv_eq_conj (AddChar.norm_apply _ _)]

theorem char_orthogonal [NeZero q] (a : ZMod q) :
    ∑ z : ZMod q, ZMod.stdAddChar (z*a) = if a = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

/-- Sums over fibers of any surjective homomorphism of finite groups. -/
theorem sum_hom {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (Fintype.card H : ℂ) * ∑ x, f (π x) = (Fintype.card G : ℂ) * ∑ y, f y := by
  have he (y : H) : ∑ x, f (π x * y) = ∑ x, f (π x) := by
    obtain ⟨z,rfl⟩ := hπ y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight z) (fun x => f (π x))
  calc
    _ = ∑ y : H, ∑ x, f (π x * y) := by simp_rw [he]; simp
    _ = ∑ x : G, ∑ y, f y := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.mulLeft (π x)) f
    _ = _ := by simp

theorem sum_units_map [NeZero q] [NeZero d] (h : d ∣ q) (f : (ZMod d)ˣ → ℂ) :
    (d.totient : ℂ) * ∑ x, f (ZMod.unitsMap h x) =
      (q.totient : ℂ) * ∑ y, f y := by
  simpa only [ZMod.card_units_eq_totient] using
    sum_hom (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) f
