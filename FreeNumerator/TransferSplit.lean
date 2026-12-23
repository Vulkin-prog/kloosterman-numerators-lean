module

public import FreeNumerator.Reconstruction

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}


def window (F D : ℝ) := (upto D).filter (fun f : ℕ => F < (f:ℝ))
def medium (D U : ℝ) (q : ℕ) := (lowSet D q).filter (fun k => U < (denom q k:ℝ))
def middle (F K D : ℝ) := window F (min K D)

theorem mem_pos (hf : 0 < f) : f ∈ upto D ↔ (f:ℝ) ≤ D := by
  rw [upto,mem_Ioc,and_iff_right hf,Nat.le_floor_iff' hf.ne']

theorem in_window (hf : 0 < f) : f ∈ window F D ↔ F < (f:ℝ) ∧ (f:ℝ) ≤ D := by
  rw [window,mem_filter,mem_pos hf,and_comm]

theorem low_diff [NeZero q] (z : DC q → ℂ) (h : (denom q k:ℝ) ≤ D) (F : ℝ) :
    project univ z k - project (pool (upto F) q) z k = project (pool (window F D) q) z k := by
  simp only [project,pool,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun χ _ => ?_
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  simp only [mem_pos hp,in_window hp]
  by_cases hn : coef χ k = 0
  · simp [hn]
  have hb : (χ.conductor:ℝ) ≤ D := (Nat.cast_le.mpr <| Nat.le_of_dvd
    (den_pos (NeZero.pos _) _) (support hn)).trans h
  rcases le_or_gt (χ.conductor:ℝ) F with hf|hf
  · simp [hf,hf.not_gt]
  · simp [hf,hf.not_ge,hb]

theorem band_split [NeZero q] (z : DC q → ℂ) (hk : F ≤ K) (D : ℝ) (k : ℕ) :
    project (pool (window F D) q) z k =
      project (pool (window K D) q) z k + project (pool (middle F K D) q) z k := by
  unfold middle
  simp only [project,pool,sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun χ _ => ?_
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  simp only [in_window hp,le_min_iff]
  rcases le_or_gt (χ.conductor:ℝ) K with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_ge,hk.trans_lt h]

def atom (q c m n : ℕ) (s T : Finset ℕ) :=
  ∑ k ∈ s, conj (ray q k m)*project (pool T q) (zeta c n) k

theorem atomize [NeZero q] (hc : c.Coprime q) (hk : F ≤ K) (D U : ℝ) (m n : ℕ) :
    (q:ℂ)*(chiDelta F q c (m*n)-upper D q c m n) =
      atom q c m n (lowSet (min D U) q) (window F D) +
      (atom q c m n (medium D U q) (window K D) +
       atom q c m n (medium D U q) (middle F K D)) -
      atom q c m n (highSet D q) (upto F) := by
  rw [discrepancy hc]
  simp only [atom,medium,lowSet,highSet,sum_filter,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases le_or_gt (denom q k:ℝ) D with h|h
  · rw [ite_eq_left h,← mul_sub,low_diff _ h,ite_eq_right h.not_gt,sub_zero]
    rcases le_or_gt (denom q k:ℝ) U with h'|h'
    · simp [le_min_iff,h,h',h'.not_gt]
    · simp [le_min_iff,h,h',h'.not_ge]
      rw [band_split _ hk D,mul_add]
  · simp [le_min_iff,h,h.not_ge]

def Ahat (α : ℕ → ℂ) (J : Finset ℕ) (q k : ℕ) :=
  ∑ m ∈ J, α m * conj (ray q k m)
def Bhat (β : ℕ → ℂ) (I : Finset ℕ) (c : ℕ) (χ : DC q) :=
  conj (χ c) * twistI β I χ

def cellCost (q c : ℕ) (α β : ℕ → ℂ) (I J s T : Finset ℕ) :=
  ∑ k ∈ s, Ahat α J q k * project (pool T q) (Bhat β I c) k

theorem sum_atom (q c : ℕ) (α β : ℕ → ℂ) (I J s T : Finset ℕ) :
    rectangle β I J (fun m n => α m * atom q c m n s T) = cellCost q c α β I J s T := by
  have he (k : ℕ) : project (pool T q) (Bhat β I c) k =
      ∑ n ∈ I, β n * project (pool T q) (zeta c n) k := by
    simp only [project,Bhat,twistI,zeta,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hh (n : ℕ) : ∑ m ∈ J, α m * atom q c m n s T =
      ∑ k ∈ s, Ahat α J q k * project (pool T q) (zeta c n) k := by
    simp only [atom,Ahat,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [rectangle,hh,cellCost,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def errorKernel (q c : ℕ) (F D : ℝ) (α : ℕ → ℂ) (m n : ℕ) :=
  α m * (chiDelta F q c (m*n)-upper D q c m n)

theorem rect_split (hq : 0 < q) (hc : c.Coprime q) (hk : F ≤ K) (D U : ℝ)
    (α β : ℕ → ℂ) (I J : Finset ℕ) :
    (q:ℂ)*rectangle β I J (errorKernel q c F D α) =
      cellCost q c α β I J (lowSet (min D U) q) (window F D) +
      (cellCost q c α β I J (medium D U q) (window K D) +
       cellCost q c α β I J (medium D U q) (middle F K D)) -
      cellCost q c α β I J (highSet D q) (upto F) := by
  let : NeZero q := ⟨hq.ne'⟩
  simp only [← sum_atom,rectangle,errorKernel,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [mul_left_comm (q:ℂ) (β n),mul_left_comm (q:ℂ) (α m),atomize hc hk D U]
  ring
