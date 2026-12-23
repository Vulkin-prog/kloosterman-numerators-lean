module

public import FreeNumerator.WeightData

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}


def run (a q K : ℕ) := Ico a (a+K*q)

theorem one_run [NeZero q] (a : ℕ) (g : ZMod q → ℂ) :
    ∑ i ∈ range q, g ((a+i:ℕ):ZMod q) = ∑ x, g x := by
  rw [← sum_val]
  simp_rw [Nat.cast_add,natCast_zmod_val]
  exact Equiv.sum_comp (Equiv.addLeft (a:ZMod q)) g

theorem many_runs [NeZero q] (a K : ℕ) (g : ZMod q → ℂ) :
    ∑ i ∈ range (K*q), g ((a+i:ℕ):ZMod q) = K * ∑ x, g x := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp_rw [← Nat.add_assoc a (K*q)]
    rw [one_run]

theorem period_sum [NeZero q] (a K : ℕ) (g : ZMod q → ℂ) :
    ∑ m ∈ run a q K, g m = K * ∑ x, g x := by
  rw [run,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,many_runs]

def periods (M : ℝ) (q : ℕ) := ⌊M/(q:ℝ)⌋₊
def whole (M : ℝ) (q : ℕ) := run (⌊M⌋₊+1) q (periods M q)

theorem whole_ok (hm : 0 ≤ M) (hq : 0 < q) : Segment M (whole M q) := by
  have hh : (periods M q:ℝ)*q ≤ M :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  refine ⟨?_,fun a ha b hb k hl hu =>
    mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans hl,hu.trans_lt (mem_Ico.mp hb).2⟩⟩
  intro m hm'
  have hu : ⌊M⌋₊ + periods M q*q ≤ ⌊2*M⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith [Nat.floor_le hm])
  obtain ⟨ha,hb⟩ := mem_Ico.mp hm'
  exact mem_Ioc.mpr ⟨by omega,by omega⟩

theorem periods_many (hq : 0 < q) (hb : 2*q ≤ M) :
    M ≤ 2*(periods M q:ℝ)*q := by
  have h := (div_lt_iff₀ (by positivity : 0 < (q:ℝ))).mp (Nat.lt_floor_add_one (M/q))
  unfold periods
  linarith

def Drow (q c n : ℕ) (x : ZMod q) :=
  if n.Coprime q then (if x = (c:ZMod q)*(n:ZMod q)⁻¹ then (1:ℂ) else 0) -
    (1 : DC q) x / q.totient else 0

theorem Drow_nat (hc : c.Coprime q) (n m : ℕ) :
    Drow q c n m = delta q c (m*n) := by
  rw [Drow,delta]
  by_cases hn : n.Coprime q
  · simp only [ite_eq_left hn,eq_comm (a := (m:ZMod q)) (b := (c:ZMod q)*(n:ZMod q)⁻¹),eq_inv hn]
    by_cases hm : m.Coprime q
    · rw [ite_eq_left (hm.mul_left hn),MulChar.one_apply (unit_nat hm),one_div]
    · have h : ¬(m*n).Coprime q := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
      rw [ite_eq_right h,MulChar.map_nonunit _ (fun h => hm ((isUnit_iff_coprime ..).mp h)),zero_div]
  · have he : ¬((m*n:ℕ):ZMod q) = c := fun h => hn
      (Nat.coprime_mul_iff_left.mp ((cop_change ((natCast_eq_natCast_iff ..).mp h)).mpr hc)).2
    rw [ite_eq_right hn,ite_eq_right he,ite_eq_right (fun h =>
      hn (Nat.coprime_mul_iff_left.mp h).2),sub_zero]

theorem Drow_zero [NeZero q] (c n : ℕ) : ∑ x, Drow q c n x = 0 := by
  by_cases hn : n.Coprime q
  · simp only [Drow,ite_eq_left hn,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      ← sum_div,MulChar.sum_one_eq_card_units,card_units_eq_totient,div_self (phi_ne (q := q)),
      sub_self]
  · simp [Drow,hn]

theorem extract_period [NeZero q] (hχ : χ ≠ 1) (n : ℕ) :
    ∑ x, conj (χ x) * Drow q 1 n x = χ n := by
  by_cases hn : n.Coprime q
  · have hh (x : ZMod q) : conj (χ x) * (1 : DC q) x = conj (χ x) := by
      by_cases h : IsUnit x
      · rw [MulChar.one_apply h,mul_one]
      · simp [χ.map_nonunit h]
    simp only [Drow,ite_eq_left hn,Nat.cast_one,one_mul,mul_sub,mul_ite,mul_one,mul_zero,
      sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_div_assoc,hh,← sum_div,← map_sum,
      MulChar.sum_eq_zero_of_ne_one hχ,map_zero,zero_div,sub_zero,char_inv _ _ (unit_nat hn),
      Complex.conj_conj]
  · simp [Drow,hn,χ.map_nonunit (fun h => hn ((isUnit_iff_coprime ..).mp h))]
