module

public import FreeNumerator.PrimeBoxes
public import FreeNumerator.Maxima

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}


variable {y : ℝ} {w : Pattern j} {s : Slot j} {t : Bool}

def window (x y : ℝ) := (box x).filter (fun ℓ : ℕ => (ℓ:ℝ) ≤ y)

lemma mem_window (hx : 0 ≤ x) (hy : y ≤ 2*x) :
    ℓ ∈ window x y ↔ x < (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ y := by
  rw [window,mem_filter,mem_box hx]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hy⟩,h.2⟩⟩

def discrepancy (x y : ℝ) (q c : ℕ) (f : ℕ → ℝ) :=
  ∑ ℓ ∈ window x y, (f ℓ:ℂ)*delta q c ℓ

def localSum (x y M N : ℝ) (q c : ℕ) (b : Bool) (g : Fn) :=
  ∑ n ∈ box N, ∑ m ∈ box M, if m*n ∈ window x y then
    (g n:ℂ) * (free b m:ℂ) * delta q c (m*n) else 0

lemma paired (hℓ : 0 < ℓ) (g : Fn) (M N : ℝ) (q c : ℕ) (b : Bool) :
    (((slice M (free b)*slice N g) ℓ:ℝ):ℂ) * delta q c ℓ =
      ∑ n ∈ box N, ∑ m ∈ box M, if m*n = ℓ then
        (g n:ℂ) * (free b m:ℂ) * delta q c (m*n) else 0 := by
  have he : (ℓ.divisorsAntidiagonal.filter fun p => p.1 ∈ box M ∧ p.2 ∈ box N) =
      ((box M ×ˢ box N).filter fun p => p.1*p.2 = ℓ) := by
    ext p
    rw [mem_filter,Nat.mem_divisorsAntidiagonal,mem_filter,mem_product]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,hℓ.ne'⟩,h.1⟩⟩
  let V (p : ℕ × ℕ) := (g p.2:ℂ) * (free b p.1:ℂ) * delta q c (p.1*p.2)
  calc
    _ = ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ∈ box M ∧ p.2 ∈ box N, V p := by
      rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_filter]
      refine sum_congr rfl fun p hp => ?_
      dsimp only [V]
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1,slice_apply,slice_apply]
      by_cases hm : p.1 ∈ box M <;> by_cases hn : p.2 ∈ box N <;>
        simp [hm,hn,mul_comm]
    _ = _ := by
      rw [he,sum_filter,sum_product,sum_comm]

lemma sliced_sum (x y M N : ℝ) (q c : ℕ) (b : Bool) (g : Fn) :
    discrepancy x y q c (slice M (free b)*slice N g : Fn) = localSum x y M N q c b g := by
  rw [discrepancy,localSum]
  refine Eq.trans (sum_congr rfl fun ℓ hℓ => paired
    (pos_box (mem_filter.mp hℓ).1) g M N q c b) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by rw [sum_ite_eq]

theorem split_other (hx : 0 ≤ x) (M : ℝ) (y : ℝ) (q c : ℕ) (b : Bool) (g : Fn) :
    discrepancy x y q c (slice M (free b)*g : Fn) =
      ∑ N ∈ dyads (2*x), localSum x y M N q c b g := by
  simp_rw [← sliced_sum,discrepancy]
  rw [sum_comm]
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [← sum_mul,← Complex.ofReal_sum,← _root_.sum_apply,← mul_sum]
  have he := conv_eq (a := slice M (free b)) (b := slice M (free b))
    (fun _ _ => rfl) (fun _ h => split g h) (le_box hx (mem_filter.mp hℓ).1)
  rw [he]

theorem piece_discrepancy (hx : 0 ≤ x) (hs : kind s = some t) (w : Pattern j)
    (z y : ℝ) (q c : ℕ) :
    discrepancy x y q c (piece z w) =
      ∑ N ∈ dyads (2*x), localSum x y (w s) N q c t (rest z w s) := by
  rw [take_free z w hs,split_other hx]

theorem empty_sum (hx : 0 ≤ x) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : ¬(x ≤ 4*(M*N) ∧ M*N ≤ 2*x)) (y : ℝ) (q c : ℕ) (b : Bool) (g : Fn) :
    localSum x y M N q c b g = 0 := by
  refine sum_eq_zero fun n hn' => sum_eq_zero fun m hm' => ite_eq_right ?_
  intro hw
  have ha := (mem_box hm).mp hm'
  have hb := (mem_box hn).mp hn'
  have he := (mem_box hx).mp (mem_filter.mp hw).1
  rw [Nat.cast_mul] at he
  exact h ⟨he.1.le.trans ((mul_le_mul ha.2 hb.2 (by positivity) (by positivity)).trans_eq (by ring)),
    (mul_le_mul ha.1.le hb.1.le hn (by positivity)).trans he.2⟩
