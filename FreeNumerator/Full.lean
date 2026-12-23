module

public import FreeNumerator.Rates
public import FreeNumerator.PrimeSet

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


theorem l1 {ι : Type*} {S : Finset ι} {f : ι → ℂ} (hx : 0 ≤ X)
    (hs : (S.card : ℝ) ≤ 2*X) (hf : ∑ i ∈ S, ‖f i‖^2 ≤ X) :
    ∑ i ∈ S, ‖f i‖ ≤ 2*X := by
  apply le_of_sq_le_sq _ (by positivity)
  exact sum_sq_bound.trans <| (mul_le_mul hs hf (by positivity)
    (by positivity)).trans (by nlinarith [sq_nonneg X])

theorem crude (h : Stage d P X Q N H U R) (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q)
    (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N) : ‖full d Q N H lam β‖ ≤ 8*(Q*N*H) := by
  have hn := h.np; have hq := h.qp; have hh := h.hp
  have h1 := l1 hq.le (card_box hq.le) hw
  have h2 := l1 hn.le (card_box hn.le) hb
  have hi (n : ℕ) : ‖inner d Q H lam n‖ ≤ 2*Q*(2*H) := by
    refine (norm_sum_le ..).trans <| le_trans ?_
      (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (by intros; positivity))
    intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.block.waves h.amp.hu.1 (mem_filter.mp hs).1 _) (by positivity)
  refine (norm_sum_le ..).trans <| le_trans ?_ ((mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ 2*Q*(2*H))).trans (by apply le_of_eq; ring))
  rw [sum_mul]
  exact sum_le_sum fun n _ => by rw [norm_mul]; gcongr; exact hi _

theorem small_amp (h : Stage d P X Q N H U R) (hL : Scale (X^8) L) (hu : U ≤ L^2)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N) :
    ‖full d Q N H lam β‖ ≤ L^6 * (Q*N*H) * blockRate Q N U H := by
  have hn := h.np; have hq := h.qp; have hh := h.hp; have hl := hL.pos; have hp := h.up
  have h1 : 1 ≤ L * gain₁ Q N U := by
    apply le_of_sq_le_sq _ (by unfold gain₁; positivity)
    rw [mul_pow,gain₁,sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ hp,one_pow,one_mul]
    exact hu.trans (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
  have ht := h1.trans (mul_le_mul_of_nonneg_left (show gain₁ Q N U ≤ blockRate Q N U H from
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (two_gain hq.le hn.le hp.le hh.le))
      (three_gain hq hn.le hp.le hh)) hl.le)
  refine (crude h hw hb).trans ?_
  have h8 : 8 ≤ L^5 := ((by norm_num : (8:ℝ) ≤ 2^20).trans hL.large).trans
    (le_self_pow₀ hL.one (by decide))
  calc
    _ ≤ L^5 * (Q*N*H) * (L * blockRate Q N U H) := by
      exact (mul_le_mul_of_nonneg_right h8 (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) ht)
    _ = _ := by ring

theorem large_amp (h : Stage d P X Q N H U (128*Q*U/N)) (hL : Scale (X^8) L)
    (hc : ∀ n ∈ box N, U ≤ L * (primes P n).card)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N) :
    ‖full d Q N H lam β‖ ≤ L^6 * (Q*N*H) * blockRate Q N U H := by
  have hn := h.np; have hq := h.qp; have hh := h.hp; have hl := hL.pos; have hp := h.up
  have hb' := budget_gain hq hn hp hh
  have hn' := rate_nn hq hn hp hh
  have he := (amplify h hc lam hb).trans <|
    mul_le_mul_of_nonneg_left ((square_bound h hL hw).trans
      (mul_le_mul_of_nonneg_left hb' (by positivity))) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < U^2)
  refine he.trans ?_
  calc
    _ = U^2 * (256*L^10 * (Q*N*H)^2 * blockRate Q N U H ^ 2) := by ring
    _ ≤ U^2 * (L^2*L^10 * (Q*N*H)^2 * blockRate Q N U H ^ 2) := by
      have := hL.factor (by norm_num : (256:ℝ) ≤ 1099511627776)
      gcongr
    _ = _ := by ring

/-- No lower logarithmic cutoff is needed for U. -/
theorem full_bound (h : Stage d (pool U) X Q N H U (128*Q*U/N)) (hL : Scale (X^8) L)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N) :
    ‖full d Q N H lam β‖ ≤ L^6 * (Q*N*H) * blockRate Q N U H := by
  rcases le_total U (L^2) with hu|hu
  · exact small_amp h hL hu hw hb
  · have hm : X ≤ X^8 := le_self_pow₀ (by linarith [h.xp]) (by decide)
    have hux : U ≤ X := by linarith [h.up,h.ux]
    exact large_amp h hL (fun n hn => enough hL hu (hux.trans hm) (pos_box hn)
      (((le_box h.np.le hn).trans h.nx).trans hm)) hw hb

