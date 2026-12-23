module

public import FreeNumerator.Converse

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



/-- The subtracted character sum at a prime has only its principal
term, throughout the entire half-open interval of cutoffs. -/
theorem prime_cut (hp : q.Prime) (ha : 1 ≤ F) (hb : F < q) (l : ℕ) :
    chiDelta F q 1 l = delta q 1 l := by
  let : NeZero q := ⟨hp.ne_zero⟩
  have he (χ : DC q) : (χ.conductor:ℝ) ≤ F ↔ (χ.conductor:ℝ) ≤ 1 := by
    rcases (Nat.dvd_prime hp).mp χ.conductor_dvd_level with h|h
    · simpa only [h,Nat.cast_one,le_refl,iff_true] using ha
    rw [h]; constructor <;> intro H <;> linarith
  rw [← principal hp.pos (Nat.coprime_one_left _)]
  simp only [chiDelta,he]

theorem some_character (hp : q.Prime) (hq : 2 < q) : ∃ χ : DC q, χ ≠ 1 := by
  let : NeZero q := ⟨hp.ne_zero⟩
  have h : 1 < Nat.card (DC q) := by
    rw [card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, Nat.totient_prime hp]
    omega
  let : Nontrivial (DC q) := Finite.one_lt_card_iff_nontrivial.mp h
  exact exists_ne 1

def signal (χ : DC q) (m : ℕ) := conj (χ m)
def repeated (χ : DC q) : Data := ⟨fun _ => signal χ,signal χ,fun _ => 1⟩
def testBox (M N : ℝ) (q : ℕ) : Region :=
  ⟨fun _ => whole N q,fun _ => whole M q,fun _ _ => 2*M⟩

lemma signal_bound (χ : DC q) (n : ℕ) : ‖signal χ n‖ ≤ 1 := by
  rw [signal,Complex.norm_conj]; exact χ.norm_le_one _

theorem signal_mean [NeZero q] (χ : DC q) (N : ℝ) :
    twistI (signal χ) (whole N q) χ = (periods N q : ℂ) * q.totient := by
  have he (x : ZMod q) : conj (χ x) * χ x = (1:DC q) x := by
    by_cases h : IsUnit x
    · rw [← char_inv χ x h,← map_mul,mul_comm, ZMod.mul_inv_of_unit _ h,map_one,MulChar.one_apply h]
    simp [MulChar.map_nonunit _ h]
  simp only [twistI,signal,he,whole,period_sum _ _ (fun x => (1:DC q) x),
    MulChar.sum_one_eq_card_units,card_units_eq_totient]

/-- Every pair of complete periods contributes exactly φ(q). -/
theorem exact_sharp (hp : q.Prime) (hχ : χ ≠ 1) (hm : 0 ≤ M)
    (ha : 1 ≤ F) (hb : F < q) (N : ℝ) :
    Csum (repeated χ) (testBox M N q) F q =
      (periods M q : ℂ) * ((periods N q : ℂ) * q.totient) := by
  let : NeZero q := ⟨hp.ne_zero⟩
  rw [← signal_mean χ,← eval_whole hχ]
  simp only [Csum,repeated,testBox,prime_cut hp ha hb]
  exact domain_rectangle hm (whole_ok hm hp.pos) _ _ _

theorem signal_l2 (χ : DC q) (n : ℕ) : l2 (box n) (signal χ) ≤ √(n:ℝ) := by
  have hcard : (box n).card = n := by
    simp only [box,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,
      Nat.floor_natCast,Nat.card_Ioc]
    change 2*n-n=n; omega
  apply sqrt_le_sqrt
  calc
    _ ≤ ∑ _ ∈ box n, (1:ℝ)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (signal_bound χ i) _
    _ = _ := by simp [hcard]

theorem permitted [NeZero q] (χ : DC q) (Q₀ : ℝ) (m n : ℕ) :
    Valid false m n Q₀ √(q:ℝ) (repeated χ) (testBox m n q) :=
  ⟨sqrt_nonneg _,fun _ _ => Nat.coprime_one_left _,signal_l2 χ n,
    fun _ _ => signal_l2 χ m,fun _ _ => whole_ok (by positivity) (NeZero.pos _),
    fun _ _ => whole_ok (by positivity) (NeZero.pos _),fun _ _ => steady_constant _,
    fun _ _ _ => rfl,fun _ _ => periodic_norm _ (fun x => χ x) χ.norm_le_one⟩
