module

public import FreeNumerator.TransferLayer

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Conduct
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open DirichletCharacter FreeNumerator.Tree
variable {ι κ : Type*} {α : ℕ → ℂ} {χ ψ : DC q}
variable {z : Data} {b : Layer ι} {V : ℕ → Finset ℕ} {S : Finset ℕ}


/-- A sufficient range for the comparison, independent of the range of
the twisted convolution theorem. W majorizes both 1 and Q/M. -/
structure Range (X M N Q W : ℝ) : Prop where
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  w : 1 ≤ W
  mw : Q ≤ M*W
  mx : M ≤ X
  nx : N ≤ X
  qx : Q ≤ X

structure Cuts (M N W F K D : ℝ) : Prop where
  f : 1 ≤ F
  fw : W*F ≤ K
  km : (K^2)^2 ≤ M
  kn : K^2 ≤ N
  kd : F*K ≤ D

namespace Range

variable (h : Range X M N Q W)
include h
lemma mp : 0 < M := zero_lt_one.trans_le h.m
lemma np : 0 < N := zero_lt_one.trans_le h.n
lemma qp : 0 < Q := zero_lt_one.trans_le h.q
lemma wp : 0 < W := zero_lt_one.trans_le h.w

lemma lower (r : Cuts M N W F K D) : F ≤ K :=
  (le_mul_of_one_le_left (zero_le_one.trans r.f) h.w).trans r.fw
lemma kp (r : Cuts M N W F K D) : 0 < K := zero_lt_one.trans_le (r.f.trans (h.lower r))
lemma d1 (r : Cuts M N W F K D) : 1 ≤ D :=
  (one_le_mul_of_one_le_of_one_le r.f (r.f.trans (h.lower r))).trans r.kd

variable (hz : z.Ok M N Q) (hb : b.Ok M N Q)
include hz hb

theorem fullA (hv : ∀ q ∈ box Q, V q ⊆ range q) (q : ℕ) (hq : q ∈ box Q) :
    b.energyA z V q ≤ 4*M^2*W := by
  have hm := h.mp
  have hq' := le_box h.qp.le hq
  have hh := mass hb.second hq hm.le (hz.second q hq)
  refine (sum_le_sum (s := b.ids) fun i hi => broad_A (pos_box hq) hm.le
    (hb.second.interval q hq i hi).sub (hv q hq) (z.α q)).trans ?_
  rw [← mul_sum]
  have ht : q+2*M ≤ 4*M*W := by nlinarith [h.mw,h.w]
  exact (mul_le_mul ht hh (by positivity) (le_trans (by positivity) ht)).trans_eq (by ring)

theorem smallA (hu : 0 ≤ U) (hu' : U^2 ≤ M)
    (hv : ∀ q ∈ box Q, V q ⊆ lowSet U q) (q : ℕ) (hq : q ∈ box Q) :
    b.energyA z V q ≤ 72*M^2 := by
  have hm := h.mp
  have hh := mass hb.second hq hm.le (hz.second q hq)
  refine (sum_le_sum (s := b.ids) fun i hi => narrow_A h.m
    (hb.second.interval q hq i hi).sub hu hu' (hv q hq) (z.α q)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem meanB (p : Logs X Z) (hv : ∀ q ∈ box Q, V q ⊆ range q)
    (hf : 0 < F) (hd : 1 ≤ D) (hdx : D ≤ 2*X) :
    ∑ q ∈ box Q, b.energyB z V (window F D) q ≤
      Q * (Z^10 * (N/F + D) * N) := by
  have hn := h.np
  have hq := h.qp
  have hd' := zero_lt_one.trans_le hd
  have ht (f : ℕ) (hf : f ∈ window F D) :
      0 < f ∧ F ≤ (f:ℝ) ∧ (f:ℝ) ≤ D := by
    have hp := upto_pos (mem_filter.mp hf).1
    exact ⟨hp,((in_window hp).mp hf).1.le,((in_window hp).mp hf).2⟩
  have hh := induced_band p hq.le h.qx h.n h.nx hf hd hdx ht hb.first z.β
  have hg (q : ℕ) (hq' : q ∈ box Q) : b.energyB z V (window F D) q ≤
      Z^2 * ∑ i ∈ b.ids, chare (window F D) z.β (b.I q i) q := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => broad_B p (pos_box hq')
      ((le_box hq.le hq').trans <| by linarith [h.qx]) (hz.cop q hq') (hv q hq') _ _ _
  refine (sum_le_sum hg).trans ?_
  rw [← mul_sum]
  have hn' := pow_le_pow_left₀ (l2_nn ..) hz.first 2
  rw [sq_sqrt hn.le] at hn'
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hn' (by positivity))) (sq_nonneg _)).trans_eq (by ring)

/-- The extra divisor count in leakage is averaged over all moduli. -/
theorem leakB (p : Logs X Z) (hv : ∀ q ∈ box Q, V q ⊆ highSet D q)
    (hd : 0 < D) (hf : 0 ≤ F) (ht : S ⊆ upto F) (hfn : F^2 ≤ N) :
    ∑ q ∈ box Q, b.energyB z V S q ≤ Q * (144 * Z^3 * (F/D) * N^2) := by
  have hn := h.np
  have hq := h.qp
  have hz' := p.pos
  have hg (q : ℕ) (hq' : q ∈ box Q) : b.energyB z V S q ≤
      q.divisors.card * (Z^2 * (F/D)) * (72*N*N) := by
    refine (sum_le_sum (s := b.ids) fun i hi => narrow_B p (pos_box hq')
      ((le_box hq.le hq').trans <| by linarith [h.qx]) (hz.cop q hq') (hv q hq')
      hd hf ht (hb.first.interval q hq' i hi).sub h.n hfn z.β).trans ?_
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mass hb.first hq' hn.le hz.first) (by positivity)) (by positivity)
  have hs : box Q ⊆ upto (2*Q) := fun _ h' => (mem_upto (by positivity)).mpr
    ⟨pos_box h',le_box hq.le h'⟩
  have hh : ∑ q ∈ box Q, (q.divisors.card:ℝ) ≤ 2*Q*Z :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (p.mean_tau (by linarith [h.qx]) (by positivity))
  refine (sum_le_sum hg).trans ?_
  rw [← sum_mul,← sum_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (by positivity)) (by positivity)).trans_eq (by ring)
