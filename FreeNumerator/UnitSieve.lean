module

public import FreeNumerator.UnitFourier

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod PrimeVariance Real
namespace Additive
variable {W N X L : ℝ} {β : ℕ → ℂ} {q l b : ℕ} {c : ℕ → ℕ} {I : ℕ → Finset ℕ}


theorem aggregate (hw : 0 < W) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) :
    ∑ d ∈ box W, ∑ l ∈ d.divisors, (l:ℝ)*f l ≤ (2*W)*∑ l ∈ upto (2*W), f l := by
  have he (d : ℕ) (hd : d ∈ box W) : d.divisors = (upto (2*W)).filter (· ∣ d) := by
    ext l
    rw [mem_filter,mem_upto (by positivity),Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (pos_box hd),
      (Nat.cast_le.mpr <| Nat.le_of_dvd (pos_box hd) h.1).trans (le_box hw.le hd)⟩,h.1⟩,
      fun h => ⟨h.2,(pos_box hd).ne'⟩⟩
  rw [sum_congr rfl (fun d hd => by rw [he d hd,sum_filter]),sum_comm,mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (l:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (multiples_bound (fun d hd => ⟨pos_box hd,le_box hw.le hd⟩) (by positivity) (upto_pos hl)) (hf _)

theorem full_sieve (hL : Scale X L) (hw : 0 < W) (hn : 1 ≤ 2*N) (hx : 2*W ≤ X)
    (hc : ∀ d ∈ box W, (c d).Coprime d) (β : ℕ → ℂ) :
    l2 (box W) (fun d => Ksum β d (c d) (box N)) ≤
      L^4 * √(N+W^2) * l2 (box N) β := by
  have hl := hL.pos; have hn' : 0 < N := by linarith
  have hβ := l2_nn (box N) β
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_sq,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have he := (aggregate hw (energy β N) (energy_nn β N)).trans
    (mul_le_mul_of_nonneg_left (large_sieve hw.le hn β) (by positivity))
  refine (sum_le_sum (fun d hd => Ksum_square hL hw hx hd (hc d hd) β N)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_assoc (L^7/W),div_mul_eq_mul_div,show L^7*(2*W) / W = L^7*2 by field_simp]
  calc
    _ ≤ L^7 * 2 * (56 * (N + W^2) * l2 (box N) β ^ 2) := by gcongr; nlinarith [sq_nonneg W]
    _ = L^7 * 112 * (N+W^2) * l2 (box N) β ^ 2 := by ring
    _ ≤ L^7 * L * (N+W^2) * l2 (box N) β ^ 2 := by
      have := (by norm_num : (112:ℝ) ≤ 2^20).trans hL.large
      gcongr
    _ = _ := by ring

/-- Additive large sieve bound with arbitrary cut intervals at each modulus. -/
theorem unit_sieve (hL : Scale X L) (hw : 0 < W) (hn : 1 ≤ 2*N) (hx : 2*W ≤ X)
    (hy : 2*N ≤ X) (hc : ∀ d ∈ box W, (c d).Coprime d)
    (hi : ∀ d ∈ box W, Segment N (I d)) (β : ℕ → ℂ) :
    l2 (box W) (chosenK β c I) ≤ L^6 * √(N+W^2) * l2 (box N) β := by
  have hn' : 0 < N := by linarith
  have hβ := l2_nn (box N) β; have hl := hL.pos
  apply l2_le (by positivity)
  intro w
  have hw' := l2_nn (box W) w
  let f (d n : ℕ) := w d * (β n * recPhase d (c d:ZMod d) n)
  have he : ∑ d ∈ box W, w d * chosenK β c I d =
      ∑ d ∈ box W, ∑ n ∈ I d, f d n := by
    simp only [chosenK,Ksum,mul_sum,Int.cast_natCast,f]
  rw [he]
  refine le_trans (Cut.remove hL hn'.le hy
    (by positivity : 0 ≤ l2 (box W) w * (L^4 * √(N+W^2) * l2 (box N) β))
    hi f ?_) (by apply le_of_eq; ring)
  intro a b ha hb
  let β' (n : ℕ) := b n * β n
  let w' (d : ℕ) := a d * w d
  have hs : l2 (box N) β' = l2 (box N) β := by
    apply l2_congr; intro n _; rw [show β' n = _ from rfl,norm_mul,hb,one_mul]
  have hl' : l2 (box W) w' ≤ l2 (box W) w := l2_mono fun d hd =>
    by rw [show w' d = _ from rfl,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha _ hd)
  have hh := full_sieve hL hw hn hx hc β'
  rw [hs] at hh
  refine le_trans (le_of_eq ?_) ((l2_dot ..).trans (mul_le_mul hl' hh (l2_nn ..) hw'))
  apply congrArg norm
  refine sum_congr rfl fun d _ => ?_
  simp only [Ksum,mul_sum,β',w',f,Int.cast_natCast]
  exact sum_congr rfl fun n _ => by ring
