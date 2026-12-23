module

public import FreeNumerator.OffSum

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


abbrev Pair := ℕ × ℕ
def idx (Q : ℝ) (P : Finset ℕ) := box Q ×ˢ P
def prod (i : Pair) := i.1 * i.2
def resid (n : ℕ) (i : Pair) := prod i % n

def ampl (d : Block) (H : ℝ) (lam : ℕ → ℂ) (n : ℕ) (i : Pair) :=
  if n.Coprime (prod i) then lam i.1 * d.waves H i.1 n else 0

def cell (P : Finset ℕ) (Q H : ℝ) (d : Block) (lam : ℕ → ℂ) (n x : ℕ) :=
  ∑ i ∈ idx Q P with resid n i = x, ampl d H lam n i

def W (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :=
  ∑ n ∈ box N, ∑ x ∈ range n, ‖cell P Q H d lam n x‖^2

theorem W_nn (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :
    0 ≤ W P Q N H d lam := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem resid_mem (hn : 0 < n) (i : Pair) : resid n i ∈ range n :=
  mem_range.mpr (Nat.mod_lt _ hn)

theorem at_n (hn : 0 < n) (P : Finset ℕ) (Q H : ℝ) (d : Block) (lam : ℕ → ℂ) :
    ((∑ x ∈ range n, ‖cell P Q H d lam n x‖^2:ℝ):ℂ) =
    ∑ i ∈ idx Q P, ∑ j ∈ idx Q P,
      if meetAt i.1 i.2 j.1 j.2 n then
        lam i.1 * conj (lam j.1) * (d.waves H i.1 n * conj (d.waves H j.1 n)) else 0 := by
  refine (orthogonal_sum (s := idx Q P) (fun i _ => resid_mem hn i) (ampl d H lam n)).trans ?_
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : meetAt i.1 i.2 j.1 j.2 n ↔ n.Coprime (prod i) ∧ n.Coprime (prod j) ∧
      resid n i = resid n j := Iff.rfl
  dsimp only [ampl]
  by_cases hm : meetAt i.1 i.2 j.1 j.2 n
  · obtain ⟨a,b,c⟩ := he.mp hm
    rw [ite_eq_left hm,ite_eq_left c,ite_eq_left a,ite_eq_left b,map_mul]
    ring
  · rw [ite_eq_right hm]
    split_ifs with hc ha hb <;> first | exact (hm (he.mpr ⟨ha,hb,hc⟩)).elim | simp

theorem W_expand (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :
    (W P Q N H d lam : ℂ) =
    ∑ i ∈ idx Q P, ∑ j ∈ idx Q P, weighted d N H lam i.1 i.2 j.1 j.2 := by
  rw [W,Complex.ofReal_sum,sum_congr rfl (fun n hn => at_n (pos_box hn) P Q H d lam)]
  simp only [weighted,corr,mul_sum, sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

def diag (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :=
  ∑ i ∈ idx Q P, ∑ j ∈ idx Q P with prod i = prod j, weighted d N H lam i.1 i.2 j.1 j.2

def bad (s t u v : ℕ) := s*u ≠ t*v ∧ ¬Good s u t v

def err (P : Finset ℕ) (Q N H : ℝ) (d : Block) (lam : ℕ → ℂ) :=
  ∑ s ∈ box Q, ∑ t ∈ box Q, ∑ p ∈ P ×ˢ P with bad s t p.1 p.2,
    weighted d N H lam s p.1 t p.2

theorem split (h : Stage d P X Q N H U R) (lam : ℕ → ℂ) :
    (W P Q N H d lam : ℂ) =
    diag P Q N H d lam + err P Q N H d lam + offSum P Q N H d lam := by
  rw [W_expand]
  simp only [diag,err,offSum,regular,idx,sum_filter,sum_product]
  simp_rw [sum_comm (t := box Q) (s := P)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_congr rfl fun u hu =>
    sum_congr rfl fun v _ => ?_
  by_cases hg : Good s u t v
  · simp [hg,bad,prod,hg.ne (h.amp.prime _ hu)]
  by_cases he : s*u = t*v <;> simp [bad,hg,prod,he]
