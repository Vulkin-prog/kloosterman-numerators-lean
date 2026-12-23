module

public import FreeNumerator.Fractions
public import FreeNumerator.Norms
public import FreeNumerator.Reindex
public import PrimeVariance.Farey

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open PrimeVariance

namespace Additive
variable {W N : ℝ} {β : ℕ → ℂ}

def Z (β : ℕ → ℂ) (N θ : ℝ) :=
  ∑ n ∈ box N, β n * phase (n*θ)
def energy (β : ℕ → ℂ) (N : ℝ) (l : ℕ) :=
  ∑ v ∈ units l, ‖Z β N ((v:ℝ)/l)‖^2

theorem energy_nn (β : ℕ → ℂ) (N : ℝ) (l : ℕ) : 0 ≤ energy β N l :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sum {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (β : ℕ → ℂ) (N : ℝ) :
    ∑ u : Farey.Points q, ‖Z β N (Farey.freq q u)‖^2 =
    ∑ i, energy β N (q i) := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ =>
    sum_val_units (q i) (fun v => ‖Z β N ((v:ℝ)/q i)‖^2)

def signed (s : Finset ℕ) := s.image (fun i : ℕ => (i:ℤ))

theorem sum_signed {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℤ → M) :
    ∑ n ∈ signed s, f n = ∑ n ∈ s, f n := by
  unfold signed
  rw [sum_image (by
      intro i _ j _ he; exact Int.ofNat_injective he)]

theorem large_sieve (hw : 0 ≤ W) (hn : 1 ≤ 2*N) (β : ℕ → ℂ) :
    ∑ l ∈ upto (2*W), energy β N l ≤ (56*N+16*W^2) * l2 (box N) β ^ 2 := by
  let A := upto (2*W)
  let q (l : A) := l.val
  let : ∀ l, NeZero (q l) := fun l => ⟨(upto_pos l.property).ne'⟩
  have hc : Farey.CommonBound q ((2*W)^2) := by
    intro i j
    have hh (i : A) : (q i:ℝ) ≤ 2*W := ((mem_upto (by positivity)).mp i.property).2
    refine ⟨q i*q j,Nat.mul_pos (NeZero.pos _) (NeZero.pos _),?_,dvd_mul_right ..,dvd_mul_left ..⟩
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (hh _) (hh _) (by positivity) (by positivity)
  have ht (m : ℤ) (hm : m ∈ signed (box N)) : 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+2*N := by
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hm
    rw [Int.cast_zero,zero_add,Int.cast_natCast]
    exact ⟨by omega,le_box (by linarith) hn'⟩
  have hall := Farey.sieve q Subtype.val_injective hc (by positivity) hn
    _ _ ht (fun m => β m.toNat)
  rw [← sum_coe_sort A,← energy_sum q,l2_sq]
  simp only [sum_signed,Int.toNat_natCast,Int.cast_natCast] at hall
  rw [show 56*N+16*W^2 = 28*(2*N)+4*(2*W)^2 by ring]
  exact hall
