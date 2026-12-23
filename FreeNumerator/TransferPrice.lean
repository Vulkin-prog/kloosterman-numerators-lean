module

public import FreeNumerator.TransferRange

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


def rate (N W F D : ℝ) := 1/F + W*(D/N)
def price (Z M N W F D : ℝ) := Z^6*(M*N)*√(rate N W F D)

namespace Range
variable (h : Range X M N Q W) (p : Logs X Z) (r : Cuts M N W F K D)
  (hz : z.Ok M N Q) (hb : b.Ok M N Q)

include h r
lemma pay {x y : ℝ} (hy : y ≤ rate N W F D)
    (hx : x^2 ≤ Z^12*(M*N)^2*y) : x ≤ price Z M N W F D := by
  have hm := h.mp; have hn := h.np; have hw := h.wp
  have hf := zero_lt_one.trans_le r.f
  have hd := zero_lt_one.trans_le (h.d1 r)
  have he : 0 ≤ rate N W F D := by unfold rate; positivity
  unfold price
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,sq_sqrt he]
  exact hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))

include p hz hb

theorem pay_leak {T U : ℝ} (hv : ∀ q ∈ box Q, V q ⊆ highSet U q)
    (hu : 0 < U) (ht : 0 ≤ T) (htn : T^2 ≤ N) (hs : S ⊆ upto T)
    (hf : W*T*F ≤ U) :
    rms Q (b.part z V S) ≤ price Z M N W F D := by
  have hm := h.mp; have hn := h.np; have hw := h.wp; have hl := p.pos
  have hfp := zero_lt_one.trans_le r.f
  have hd := zero_lt_one.trans_le (h.d1 r)
  have hc : W*(T/U) ≤ 1/F := by field_simp; linarith
  refine h.pay r (hc.trans (le_add_of_nonneg_right (by positivity : 0 ≤ W*(D/N)))) ?_
  have h1 := h.fullA hz hb (fun q hq => (hv q hq).trans (filter_subset ..))
  have h2 := h.leakB hz hb p hv hu ht hs htn
  refine (b.bound z V S h.qp h1 h2 (by positivity)).trans ?_
  have he : 576*Z^3 ≤ Z^12 := by
    refine le_trans (mul_le_mul_of_nonneg_right (p.extra (by norm_num : (576:ℝ) ≤ 2^20))
      (by positivity)) ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ p.one (by decide)
  calc
    _ = 576*Z^3*(M*N)^2*(W*(T/U)) := by ring
    _ ≤ _ := by gcongr

theorem pay_small (hdx : D ≤ 2*X) :
    rms Q (b.part z (lowSet (min D (K^2))) (window F D)) ≤ price Z M N W F D := by
  have hm := h.mp; have hn := h.np; have hw := h.wp; have hl := p.pos
  have hf := zero_lt_one.trans_le r.f
  have hd := zero_lt_one.trans_le (h.d1 r)
  have hv (q : ℕ) (_ : q ∈ box Q) : lowSet (min D (K^2)) q ⊆ lowSet (K^2) q :=
    fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,(le_min_iff.mp (mem_filter.mp hk).2).2⟩
  have hc : 1/F + D/N ≤ rate N W F D :=
    add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h.w)
  refine h.pay r hc ?_
  have h1 := h.smallA hz hb (sq_nonneg K) r.km hv
  have h2 := h.meanB hz hb p (fun q hq => (hv q hq).trans (filter_subset ..)) hf (h.d1 r) hdx
  refine (b.bound z _ _ h.qp h1 h2 (by positivity)).trans ?_
  have he : 72*Z^10 ≤ Z^12 := by
    refine le_trans (mul_le_mul_of_nonneg_right (p.extra (by norm_num : (72:ℝ) ≤ 2^20))
      (by positivity)) ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ p.one (by decide)
  calc
    _ = 72*Z^10*(M*N)^2*(1/F+D/N) := by field_simp
    _ ≤ _ := by gcongr

omit h p r hz hb in
lemma middle_high (D U : ℝ) (q : ℕ) : medium D U q ⊆ highSet U q :=
  fun _ hk => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩

theorem pay_middle (hdx : D ≤ 2*X) :
    rms Q (b.part z (medium D (K^2)) (window K D)) ≤ price Z M N W F D := by
  have hm := h.mp; have hn := h.np; have hw := h.wp; have hl := p.pos
  have hf := zero_lt_one.trans_le r.f; have hk := h.kp r
  have hd := zero_lt_one.trans_le (h.d1 r)
  have hv (q : ℕ) (_ : q ∈ box Q) : medium D (K^2) q ⊆ range q :=
    (middle_high ..).trans (filter_subset ..)
  have hc : W/K + W*(D/N) ≤ rate N W F D := by
    apply add_le_add_left _ _
    rw [div_le_div_iff₀ hk hf,one_mul]
    exact r.fw
  refine h.pay r hc ?_
  have h1 := h.fullA hz hb hv
  have h2 := h.meanB hz hb p hv hk (h.d1 r) hdx
  refine (b.bound z _ _ h.qp h1 h2 (by positivity)).trans ?_
  have he : 4*Z^10 ≤ Z^12 := by
    refine le_trans (mul_le_mul_of_nonneg_right (p.extra (by norm_num : (4:ℝ) ≤ 2^20))
      (by positivity)) ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ p.one (by decide)
  calc
    _ = 4*Z^10*(M*N)^2*(W/K+W*(D/N)) := by field_simp
    _ ≤ _ := by gcongr
