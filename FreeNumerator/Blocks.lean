module

public import FreeNumerator.IntervalsBlock

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real

variable {X L Q N H U : ℝ} {d : Block}
    {lam β : ℕ → ℂ} {I : ℕ → ℕ → Finset ℕ}

theorem stage (hx : 2 ≤ X) (hq : 1 ≤ Q) (hn : 1 ≤ N) (hh : 1 ≤ H)
    (hu : H ≤ U) (hr : H ≤ 128*Q*U/N) (hs : H ≤ √Q) (hqx : Q ≤ X)
    (hnx : N ≤ X) (hux : U ≤ X) (hd : d.Valid Q H) :
    Stage d (Amp.pool U) (X^10) Q N H U (128*Q*U/N) := by
  have hx1 : 1 ≤ X := by linarith
  have hp : 0 < X := by linarith
  have hq' := zero_lt_one.trans_le hq; have hn' := zero_lt_one.trans_le hn
  have hu' := zero_lt_one.trans_le (hh.trans hu)
  have hc : 2*X ≤ X^10 := by
    refine le_trans (b := X*X) (by gcongr) ?_
    rw [← sq]; exact pow_le_pow_right₀ hx1 (by decide)
  refine ⟨hd,Amp.pool_amp hh hu,hq,hn,hs,hr,by rw [div_mul_cancel₀ _ hn'.ne'],
    (by gcongr : 2*Q ≤ 2*X).trans hc,(by gcongr : 2*N ≤ 2*X).trans hc,?_,?_⟩
  · have h64 : 64 ≤ X^9 := (by norm_num : (64:ℝ) ≤ 2^9).trans
      (pow_le_pow_left₀ (by norm_num) hx _)
    rw [show X^10 = X^9*X by ring]; gcongr
  · have h128 : 128 ≤ X^8 := (by norm_num : (128:ℝ) ≤ 2^8).trans
      (pow_le_pow_left₀ (by norm_num) hx _)
    refine (div_le_self (by positivity) hn).trans ?_
    rw [show X^10 = X^8*X*X by ring]; gcongr

/-- Finite form. X only needs to majorize the three scales. -/
theorem block_bound (hL : Scale (X^80) L) (hx : 2 ≤ X)
    (hq : 1 ≤ Q) (hn : 1 ≤ N) (hh : 1 ≤ H)
    (hu : H ≤ U) (hr : H ≤ 128*Q*U/N) (hs : H ≤ √Q) (hqx : Q ≤ X)
    (hnx : N ≤ X) (hux : U ≤ X) (hd : d.Valid Q H)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N)
    (hi : ∀ s ∈ box Q, ∀ j ∈ freqs H, Segment N (I s j)) :
    ‖bilinear Q H d I lam β‖ ≤ L^8 * (Q*N*H) * blockRate Q N U H :=
  Block.cut (stage hx hq hn hh hu hr hs hqx hnx hux hd)
    (by rw [← pow_mul]; exact hL) hw hb hi

/-- Proposition 2.2, valid on the whole indicated range starting at U = H. -/
theorem prop_2_2 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Q N U H : ℝ}, 1 ≤ Q → 1 ≤ N →
      1 ≤ H → H ≤ U → H ≤ 4*Q*U/N → H ≤ √Q → U ≤ (2*Q*N)^4 →
      ∀ (d : Block) (I : ℕ → ℕ → Finset ℕ) (lam β : ℕ → ℂ),
        d.Valid Q H → (∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) → (∑ n ∈ box N, ‖β n‖^2 ≤ N) →
        (∀ s ∈ box Q, ∀ j ∈ freqs H, Segment N (I s j)) →
      ‖bilinear Q H d I lam β‖ / (Q*N*H) ≤ C*(2*Q*N)^ε * blockRate Q N U H := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (4*80) 8 (by decide) he
  refine ⟨C,hC,?_⟩
  intro Q N U H hq hn hh hu hr hs hux d I lam β hd hw hb hi
  have hq' := zero_lt_one.trans_le hq; have hn' := zero_lt_one.trans_le hn
  have hh' := zero_lt_one.trans_le hh; have hu' := hh'.trans_le hu
  have hx : 2 ≤ 2*Q*N := by nlinarith
  obtain ⟨L,hL,hb'⟩ := h (2*Q*N) hx
  rw [pow_mul] at hL
  have hhx : 2*Q*N ≤ (2*Q*N)^4 := le_self_pow₀ (by linarith) (by decide)
  have hs' := block_bound hL (hx.trans hhx) hq hn hh hu (hr.trans (by gcongr; norm_num)) hs
    (le_trans (by nlinarith) hhx) (le_trans (by nlinarith) hhx) hux hd hw hb hi
  rw [div_le_iff₀ (by positivity),mul_right_comm _ (blockRate ..)]
  exact hs'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb' (by positivity)) (rate_nn hq' hn' hu' hh'))

