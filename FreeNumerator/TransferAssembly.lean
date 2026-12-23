module

public import FreeNumerator.TransferPrice
public import FreeNumerator.MeshNorm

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


def Layer.cost (b : Layer ι) (z : Data) (F D : ℝ) (q : ℕ) :=
  ∑ i ∈ b.ids, rectangle z.β (b.I q i) (b.J q i) (errorKernel q (z.c q) F D (z.α q))

theorem Layer.expand (b : Layer ι) (z : Data) (hq : 0 < q) (hc : (z.c q).Coprime q)
    (hk : F ≤ K) (D U : ℝ) :
    b.cost z F D q = b.part z (lowSet (min D U)) (window F D) q +
      (b.part z (medium D U) (window K D) q + b.part z (medium D U) (middle F K D) q) -
      b.part z (highSet D) (upto F) q := by
  apply mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)
  rw [cost,mul_sum]
  simp only [rect_split hq hc hk D U,part,sum_sub_distrib,sum_add_distrib,mul_add,mul_sub,
    mul_inv_cancel_left₀ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]

theorem Range.pay_layer (h : Range X M N Q W) (p : Logs X Z) (r : Cuts M N W F K D)
    (hdx : D ≤ 2*X) (hz : z.Ok M N Q) (hb : b.Ok M N Q) :
    rms Q (b.cost z F D) ≤ 4*price Z M N W F D := by
  have hk := h.kp r
  have hf := zero_lt_one.trans_le r.f
  have hd := zero_lt_one.trans_le (h.d1 r)
  have he : middle F K D ⊆ upto K := by
    intro f h'
    have hp := upto_pos (mem_filter.mp h').1
    exact (mem_pos hp).mpr (le_min_iff.mp ((in_window hp).mp h').2).1
  have hl := h.pay_leak p r hz hb (fun q _ => Range.middle_high D (K^2) q)
    (by positivity) hk.le r.kn he (by rw [mul_right_comm,sq]; gcongr; exact r.fw)
  have hr := h.pay_leak p r hz hb (fun q _ => Subset.refl (highSet D q)) hd hf.le
    ((pow_le_pow_left₀ hf.le (h.lower r) 2).trans r.kn) (Subset.refl (upto F))
    (by rw [mul_comm _ F]; exact (mul_le_mul_of_nonneg_left r.fw hf.le).trans r.kd)
  have hu := h.pay_small p r hz hb hdx
  have hv := h.pay_middle p r hz hb hdx
  rw [rms_congr (fun q hq => b.expand z (pos_box hq) (hz.cop q hq) (h.lower r) D (K^2))]
  refine (rms_pair (g := fun q => b.part z (lowSet (min D (K^2))) (window F D) q +
      (b.part z (medium D (K^2)) (window K D) q + b.part z (medium D (K^2)) (middle F K D) q))
    (h := b.part z (highSet D) (upto F)) fun _ _ => norm_sub_le ..).trans ?_
  refine le_trans (add_le_add ((rms_add ..).trans
    (add_le_add hu ((rms_add ..).trans (add_le_add hv hl)))) hr) ?_
  exact le_of_eq (by ring)
