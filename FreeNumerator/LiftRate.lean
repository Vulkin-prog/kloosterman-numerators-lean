module

public import FreeNumerator.Descent

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace Lift
variable {Q N W Y D X L : ℝ} {β : ℕ → ℂ} {q a d v g : ℕ} {I : Finset ℕ}


lemma lift_rate {G : ℝ} (hq : 0 < Q) (hn : 0 < N) (hd : 0 < D) (hw : 0 < W)
    (hg : 1 ≤ G) (h1 : D ≤ 2*W) (h2 : W < 2*Q/G) :
    freeRate W (N/G) W ≤ 2*G*freeRate Q N D := by
  have hp := zero_lt_one.trans_le hg
  have hh := log_nonneg hg
  have ht := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have ha := log_le_log hd h1; have hb := log_le_log hw h2.le
  rw [log_mul (by norm_num) hw.ne'] at ha
  rw [log_div (by positivity) hp.ne',log_mul (by norm_num) hq.ne'] at hb
  unfold freeRate primary
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (by take_logs; linarith) (by take_logs; linarith))
    (by take_logs; linarith)

theorem shrink_full (hn : 0 ≤ N) (hg : 0 < g) :
    shrink N (box N) g = box (N/g) := by
  ext m
  rw [shrink,mem_filter,← in_scaled hn hg,and_self]

theorem total_energy (hL : Scale X L) (hn : 0 < N) (hx : 2*N ≤ X) (β : ℕ → ℂ) :
    ∑ g ∈ upto (2*N), l2 (box (N/g)) (restrictSeq β g) ^ 2 ≤ L * l2 (box N) β ^ 2 := by
  have he (g : ℕ) (hg : g ∈ upto (2*N)) :
      l2 (box (N/g)) (restrictSeq β g) ^ 2 = ∑ n ∈ box N, if g ∣ n then ‖β n‖^2 else 0 := by
    rw [← sum_filter,sum_shrink (Subset.refl _) hn.le (upto_pos hg),shrink_full hn.le (upto_pos hg),
      l2_sq]
    rfl
  rw [sum_congr rfl he,sum_comm,l2_sq,mul_sum]
  refine sum_le_sum fun n hn' => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_
    (hL.divisors ((le_box hn.le hn').trans hx))) (sq_nonneg _)
  exact Nat.cast_le.mpr <| card_le_card fun _ h => Nat.mem_divisors.mpr
    ⟨(mem_filter.mp h).2,(pos_box hn').ne'⟩

lemma le_scale (hg : 0 < g) (hq : 0 < Q) : 2*Q/g ≤ 2*Q :=
  div_le_self (by positivity) (by exact_mod_cast hg)

lemma by_dyad (hL : Scale (X^80) L) (hx : 2 ≤ X) (hq : 0 < Q) (hn : 0 < N)
    (hqx : 2*Q ≤ X) (hnx : 2*N ≤ X) (hd : 0 < D) (hg : g ∈ upto (2*N))
    (hw : W ∈ cover D (2*Q/g)) (β : ℕ → ℂ) :
    ∑ q ∈ box Q, piece β N W g q ≤ 8*L^18*Q*N*freeRate Q N D ^ 2 *
      l2 (box (N/g)) (restrictSeq β g) ^ 2 := by
  have hl := hL.pos; have hw' := cover_pos hw
  obtain ⟨hg',hgn⟩ := (mem_upto (by positivity)).mp hg
  have hh := (mem_filter.mp hw).2
  have hs := unit_max hL hx hw'
    (show 1 ≤ 2*(N/g) by rw [← mul_div_assoc]; exact (one_le_div (by positivity)).mpr hgn)
    (hh.2.le.trans ((le_scale hg' hq).trans hqx)) ((div_le_self hn.le
      (show (1:ℝ) ≤ g by exact_mod_cast hg')).trans (by linarith)) (restrictSeq β g)
  have hβ := l2_nn (box (N/g)) (restrictSeq β g)
  have he := hs.trans (mul_le_mul_of_nonneg_left (lift_rate hq hn hd hw'
    (by exact_mod_cast hg') hh.1 hh.2) (by positivity))
  have hs' := pow_le_pow_left₀ (sqrt_nonneg _) he 2
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)] at hs'
  refine (piece_sum hq hw' hg' β N).trans
    ((mul_le_mul_of_nonneg_left hs' (by positivity)).trans ?_)
  exact le_of_eq (by field_simp; ring)
