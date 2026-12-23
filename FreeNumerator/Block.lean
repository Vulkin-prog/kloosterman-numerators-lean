module

public import FreeNumerator.CRT
public import FreeNumerator.Shared
public import FreeNumerator.Weight

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4

/-- Translated frequencies and their multipliers, with integer representatives
for the units. The outer weight is kept separate. -/
structure Block where
  c : ℕ → ℕ
  k : ℕ → ℤ
  γ : ℕ → ℕ → ℂ

namespace Block

def num (d : Block) (s h : ℕ) := (d.c s:ℤ)*(d.k s+h)

structure Valid (d : Block) (Q H : ℝ) : Prop where
  cop : ∀ s ∈ box Q, (d.c s).Coprime s
  bounded : ∀ s ∈ box Q, ∀ h ∈ freqs H, ‖d.γ s h‖ ≤ 1
  support : ∀ s ∈ box Q, ∀ h ∈ freqs H, d.γ s h ≠ 0 → (ng s (d.k s+h):ℝ) ≤ H

def wave (d : Block) (s h n : ℕ) := d.γ s h * raw s (d.num s h) n

def waves (d : Block) (H : ℝ) (s n : ℕ) :=
  ∑ h ∈ freqs H, d.wave s h n

theorem Valid.waves {d : Block} {Q H : ℝ} (hd : d.Valid Q H) (hh : 1 ≤ H)
    {s : ℕ} (hs : s ∈ box Q) (n : ℕ) : ‖d.waves H s n‖ ≤ 2*H := by
  refine (norm_sum_le ..).trans ((sum_pos_bound (X := 1) ?_).trans ?_)
  · intro j hj
    rw [wave,norm_mul,raw_norm,mul_one]
    exact hd.bounded _ hs _ hj
  rw [mul_one]; exact card_freq hh

end Block

/-- An amplifier need not consist of all primes in a dyadic interval. -/
structure Amplifier (P : Finset ℕ) (H U : ℝ) : Prop where
  hu : 1 ≤ H ∧ H ≤ U
  prime : ∀ u ∈ P, u.Prime
  large : ∀ u ∈ P, H < (u:ℝ)
  small : ∀ u ∈ P, (u:ℝ) ≤ 64*U

structure Stage (d : Block) (P : Finset ℕ) (X Q N H U R : ℝ) : Prop where
  block : d.Valid Q H
  amp : Amplifier P H U
  q : 1 ≤ Q
  n : 1 ≤ N
  hq : H ≤ Real.sqrt Q
  hr : H ≤ R
  diff : 128*Q*U ≤ R*N
  qx : 2*Q ≤ X
  nx : 2*N ≤ X
  ux : 64*U ≤ X
  rx : R ≤ X

variable {P : Finset ℕ} {X Q N H U R : ℝ} {d : Block} {x y u v s t : ℕ}

namespace Stage
variable (h : Stage d P X Q N H U R)
include h
theorem xp : 2 ≤ X := by linarith [h.qx,h.q]
theorem qp : 0 < Q := zero_lt_one.trans_le h.q
theorem np : 0 < N := zero_lt_one.trans_le h.n
theorem hp : 0 < H := zero_lt_one.trans_le h.amp.hu.1
theorem up : 0 < U := h.hp.trans_le h.amp.hu.2
theorem rp : 0 < R := h.hp.trans_le h.hr
theorem prime (hu : u ∈ P) : 0 < u := (h.amp.prime u hu).pos
theorem card : (P.card : ℝ) ≤ 64*U := by
  have := h.up
  have hsub : P ⊆ upto (64*U) := fun u hu => (mem_upto (by positivity)).mpr
    ⟨h.prime hu,h.amp.small _ hu⟩
  exact (Nat.cast_le.mpr <| card_le_card hsub).trans (upto_card (by positivity))
end Stage

/-- All four coprimalities in (st,uv)=1 plus (u,v)=1. -/
structure Good (s u t v : ℕ) : Prop where
  us : u.Coprime s
  ut : u.Coprime t
  vs : v.Coprime s
  vt : v.Coprime t
  uv : u.Coprime v

theorem Good.flip (h : Good s u t v) : Good t v s u :=
  ⟨h.vt,h.vs,h.ut,h.us,h.uv.symm⟩

theorem Good.ne (h : Good s u t v) (hu : u.Prime) : s*u ≠ t*v := by
  intro he
  have hd : u ∣ t*v := he ▸ dvd_mul_left _ _
  exact hu.not_dvd_one ((Nat.dvd_gcd dvd_rfl hd).trans
    (h.ut.mul_right h.uv).gcd_eq_one.dvd)

def meetAt (s u t v n : ℕ) :=
  n.Coprime (s*u) ∧ n.Coprime (t*v) ∧ s*u ≡ t*v [MOD n]

theorem meet_swap {n : ℕ} : meetAt s u t v n ↔ meetAt t v s u n :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

def corr (d : Block) (N H : ℝ) (s u t v : ℕ) :=
  ∑ n ∈ box N with meetAt s u t v n, d.waves H s n * conj (d.waves H t n)

theorem corr_flip (d : Block) (N H : ℝ) (s u t v : ℕ) :
    corr d N H t v s u = conj (corr d N H s u t v) := by
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply]
  refine sum_congr ?_ fun n _ => mul_comm ..
  ext n; simp only [mem_filter,meet_swap (s := t) (u := v)]

