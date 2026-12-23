module

public import FreeNumerator.Separate

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]


open FreeNumerator.Tree

def response (M D : ℝ) (β : ℕ → ℂ) (w : Trial) (q : ℕ) :=
  rectangle β w.I w.J (residual M D w.ξ q w.c)

structure Pieces (Q M N K : ℝ) (s : Finset ι) (w : ℕ → ι → Trial) : Prop where
  separate : Separate N (box Q) s (fun q b => (w q b).I)
  cop : ∀ q ∈ box Q, ∀ b ∈ s, (w q b).c.Coprime q
  segment : ∀ q ∈ box Q, ∀ b ∈ s, Segment M (w q b).J
  size : ∀ q ∈ box Q, ∀ b ∈ s, ((w q b).J.card:ℝ) ≤ 2*(M/K)

variable {s : Finset ι} {ws : ℕ → ι → Trial}

theorem Room.disjoint_sq (h : Room M N Q R)
    (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L) (hK : 1 ≤ K) (hKR : K ≤ R)
    (hp : Pieces Q M N K s ws) (β : ℕ → ℂ) :
    Q * ∑ q ∈ box Q, ∑ b ∈ s, ‖response M (cutoff (M*N)) β (ws q b) q‖^2 ≤
      (L^22 * √N * l2 (box N) β * shortPrice M R K)^2 := by
  let f (q : ℕ) (b : ι) (n : ℕ) := ∑ m ∈ (ws q b).J,
    residual M (cutoff (M*N)) (ws q b).ξ q (ws q b).c m n
  let B := (L^19 * √N * shortPrice M R K)^2/Q
  have hq := h.qp; have hm := h.mp; have hn := h.np
  have ht : SelectedBound N (box Q) s B f := by
    intro z hz γ
    let a (q : ℕ) : Trial := {ws q (z q) with I := box N}
    have hf : Family Q M N (2*(M/K)) a := by
      exact ⟨fun q hq => ⟨hp.cop q hq _ (hz q hq),Segment.all N,
        hp.segment q hq _ (hz q hq)⟩,fun q hq => hp.size q hq _ (hz q hq)⟩
    have hh := pow_le_pow_left₀ (rms_nn ..) (h.shorter hK hKR hx hL hf γ) 2
    rw [rms_sq hq.le,mul_comm Q,← le_div_iff₀ hq] at hh
    refine hh.trans (le_of_eq ?_)
    unfold B; ring
  have hi := (h.frame hK hx hL).low
  have hv := disjoint_height hp.separate ht (by unfold B; positivity) hi h.n
    (by nlinarith [h.m]) β
  refine le_trans (mul_le_mul_of_nonneg_left hv hq.le) ?_
  have h6 : L^5 ≤ L^6 := hL.pow (by decide)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h6 (by unfold B; positivity)) (sq_nonneg _)) hq.le).trans ?_
  unfold B; apply le_of_eq; field_simp

theorem boundary_pos (hr : 0 < R) : 0 < boundaryGain R := by unfold boundaryGain; positivity

theorem boundary_range (hr : 1 ≤ R) : 1 ≤ boundaryGain R ∧ boundaryGain R ≤ R := by
  have hp := zero_lt_one.trans_le hr
  unfold boundaryGain
  exact ⟨one_le_rpow hr (by norm_num),by take_logs; linarith [log_nonneg hr]⟩

theorem price_gain (hm : 0 < M) (hr : 1 ≤ R) (hk : 1 ≤ K) (hl : K ≤ boundaryGain R) :
    √K*shortPrice M R K ≤ M/boundaryGain R := by
  have hp := zero_lt_one.trans_le hr; have hp' := zero_lt_one.trans_le hk
  have hh := log_le_log hp' hl
  rw [boundaryGain,log_rpow hp] at hh
  unfold shortPrice boundaryGain; take_logs; linarith

theorem Room.assemblies (h : Room M N Q R)
    (hx : 2 ≤ M*N) (hL : Scale (((M*N)^2)^80) L) (hK : 1 ≤ K) (hKR : K ≤ boundaryGain R)
    (hp : Pieces Q M N K s ws) (hc : (s.card:ℝ) ≤ K) (hb : l2 (box N) β ≤ √N)
    {g : ℕ → ℂ} (hg : ∀ q ∈ box Q,
      ‖g q‖ ≤ ∑ b ∈ s, ‖response M (cutoff (M*N)) β (ws q b) q‖) :
    rms Q g ≤ L^22 * (M*N)/boundaryGain R := by
  have hq := h.qp; have hm := h.mp; have hn := h.np
  have hk := zero_lt_one.trans_le hK; have hr := boundary_pos h.rp
  have hl := hL.pos; have hβ := l2_nn (box N) β; have hs := shortPrice_pos hm h.rp hk
  have he := h.disjoint_sq hx hL hK (hKR.trans (boundary_range h.r).2) hp β
  have hv : rms Q g ≤ √K * (L^22 * √N * l2 (box N) β * shortPrice M R K) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rms_sq hq.le,mul_pow,sq_sqrt hk.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hk.le)
    rw [mul_left_comm K]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    rw [mul_sum]
    refine sum_le_sum fun q hq' => ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (hg q hq') _).trans (sum_sq_bound.trans
      (mul_le_mul_of_nonneg_right hc (by positivity)))
  refine hv.trans ?_
  calc
    _ = L^22 * √N * l2 (box N) β * (√K*shortPrice M R K) := by ring
    _ ≤ L^22 * √N * √N * (M/boundaryGain R) := by
      exact mul_le_mul (by gcongr) (price_gain hm h.r hK hKR) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc (L^22),mul_self_sqrt hn.le]; ring
