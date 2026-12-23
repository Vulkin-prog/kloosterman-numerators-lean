module

public import FreeNumerator.Norms
public import FreeNumerator.Blocks

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real

variable {X L Q N H U : ℝ} {d : Block}
    {lam β : ℕ → ℂ} {I : ℕ → ℕ → Finset ℕ}

def rowSum (d : Block) (I : ℕ → ℕ → Finset ℕ) (H : ℝ) (β : ℕ → ℂ) (s : ℕ) :=
  ∑ j ∈ freqs H, d.γ s j * Ksum β s (d.num s j) (I s j)

theorem Ksum_smul (β : ℕ → ℂ) (q : ℕ) (b : ℤ) (I : Finset ℕ) (c : ℂ) :
    Ksum (fun n => c * β n) q b I = c * Ksum β q b I := by
  simp only [Ksum,mul_sum,mul_assoc]

theorem row_smul (β : ℕ → ℂ) (s : ℕ) (c : ℂ) :
    rowSum d I H (fun n => c * β n) s = c * rowSum d I H β s := by
  simp only [rowSum,Ksum_smul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

/-- Duality in the outer weight and homogeneity in the input sequence. -/
theorem block_l2 (hL : Scale (X^80) L) (hx : 2 ≤ X)
    (hq : 1 ≤ Q) (hn : 1 ≤ N) (hh : 1 ≤ H)
    (hu : H ≤ U) (hr : H ≤ 128*Q*U/N) (hs : H ≤ √Q) (hqx : Q ≤ X)
    (hnx : N ≤ X) (hux : U ≤ X) (hd : d.Valid Q H) (β : ℕ → ℂ)
    (hi : ∀ s ∈ box Q, ∀ j ∈ freqs H, Segment N (I s j)) :
    l2 (box Q) (rowSum d I H β) ≤
      L^8 * √(Q*N) * l2 (box N) β * H * blockRate Q N U H := by
  have hq' := zero_lt_one.trans_le hq; have hn' := zero_lt_one.trans_le hn
  have hh' := zero_lt_one.trans_le hh; have hu' := hh'.trans_le hu
  have hr' := rate_nn hq' hn' hu' hh'
  have hb := l2_nn (box N) β
  apply l2_test hq' (by positivity)
  intro w hw
  let F (c : ℝ) := ‖bilinear Q H d I w (fun n => (c:ℂ) * β n)‖
  let B := √Q * (L^8 * √(Q*N) * H * blockRate Q N U H)
  have he : F 1 = ‖∑ s ∈ box Q, w s * rowSum d I H β s‖ := by
    simp [F,bilinear,rowSum]
  rw [← he]
  refine le_trans (rescale (f := β) (S := box N) hn'
    (by unfold B; positivity : 0 ≤ B) F ?_ ?_) (by unfold B; apply le_of_eq; ring)
  · intro c hc
    rw [he,show F c = ‖∑ s ∈ box Q, w s * rowSum d I H (fun n => (c:ℂ)*β n) s‖ by rfl]
    simp_rw [row_smul,mul_left_comm _ (c:ℂ)]
    rw [← mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  · intro c _ h
    refine (block_bound hL hx hq hn hh hu hr hs hqx hnx hux hd hw h hi).trans ?_
    unfold B
    rw [sqrt_mul hq'.le]
    apply le_of_eq
    ring_nf
    rw [sq_sqrt hn'.le,sq_sqrt hq'.le]
    ring

