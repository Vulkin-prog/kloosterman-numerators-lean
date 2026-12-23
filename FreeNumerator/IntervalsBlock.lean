module

public import FreeNumerator.Full
public import FreeNumerator.Remove

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4

/-- K_q(b;I), with zero extension off the units. -/
def Ksum (β : ℕ → ℂ) (q : ℕ) (b : ℤ) (I : Finset ℕ) :=
  ∑ n ∈ I, β n * recPhase q (b:ZMod q) n

def bilinear (Q H : ℝ) (d : Block) (I : ℕ → ℕ → Finset ℕ) (lam β : ℕ → ℂ) :=
  ∑ s ∈ box Q, lam s * ∑ h ∈ freqs H, d.γ s h * Ksum β s (d.num s h) (I s h)

namespace Block

def modulate (d : Block) (a : (ℕ × ℕ) → ℂ) : Block :=
  { d with γ := fun s h => a (s,h) * d.γ s h }

def summand (d : Block) (lam β : ℕ → ℂ) (i : ℕ × ℕ) (n : ℕ) :=
  lam i.1 * (d.γ i.1 i.2 * (β n * recPhase i.1 (d.num i.1 i.2:ZMod i.1) n))

variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
    {lam β : ℕ → ℂ} {I : ℕ → ℕ → Finset ℕ}

theorem flatten (d : Block) (Q H : ℝ) (I : ℕ → ℕ → Finset ℕ) (lam β : ℕ → ℂ) :
    bilinear Q H d I lam β =
    ∑ i ∈ box Q ×ˢ freqs H, ∑ n ∈ I i.1 i.2, d.summand lam β i n := by
  simp only [bilinear,Ksum,mul_sum,sum_product,summand]

theorem uncut (d : Block) (Q N H : ℝ) (lam β : ℕ → ℂ) (a : (ℕ × ℕ) → ℂ) (b : ℕ → ℂ) :
    ∑ i ∈ box Q ×ˢ freqs H, ∑ n ∈ box N, a i*b n * d.summand lam β i n =
      Amp.full (d.modulate a) Q N H lam (fun n => b n * β n) := by
  rw [sum_comm,Amp.full]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_product,Amp.inner,sum_filter,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases hn : n.Coprime s
  · rw [ite_eq_left hn,waves,mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [summand,wave,modulate,num,raw,recPhase]
    rw [ite_eq_left hn]
    ring
  · rw [ite_eq_right hn,mul_zero]
    exact sum_eq_zero fun j _ => by
      dsimp only [summand,recPhase]
      rw [ite_eq_right hn]; ring

theorem Valid.modulate {a : (ℕ × ℕ) → ℂ} (h : d.Valid Q H)
    (ha : ∀ i ∈ box Q ×ˢ freqs H, ‖a i‖ ≤ 1) : (d.modulate a).Valid Q H := by
  refine ⟨h.cop,?_,?_⟩
  · intro s hs j hj
    dsimp only [Block.modulate]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ (mem_product.mpr ⟨hs,hj⟩))).trans
      (h.bounded _ hs _ hj)
  · intro s hs j hj hn
    exact h.support _ hs _ hj (right_ne_zero_of_mul hn)

theorem cut (h : Stage d (Amp.pool U) X Q N H U (128*Q*U/N)) (hL : Scale (X^8) L)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) (hb : ∑ n ∈ box N, ‖β n‖^2 ≤ N)
    (hi : ∀ s ∈ box Q, ∀ j ∈ freqs H, Segment N (I s j)) :
    ‖bilinear Q H d I lam β‖ ≤ L^8 * (Q*N*H) * blockRate Q N U H := by
  have hn := h.np; have hq := h.qp; have hh := h.hp; have hl := hL.pos; have hu := h.up
  have hm := rate_nn hq hn hu hh
  have hx : X ≤ X^8 := le_self_pow₀ (by linarith [h.xp]) (by decide)
  rw [flatten]
  refine le_trans (Cut.remove hL hn.le (h.nx.trans hx)
    (by positivity : 0 ≤ L^6 * (Q*N*H) * blockRate Q N U H)
    (I := fun i : ℕ × ℕ => I i.1 i.2)
    (fun i hi' => hi _ (mem_product.mp hi').1 _ (mem_product.mp hi').2) _ ?_)
    (by apply le_of_eq; ring)
  intro a b ha hb'
  rw [uncut]
  have ha' : Stage (d.modulate a) (Amp.pool U) X Q N H U (128*Q*U/N) :=
    { h with block := h.block.modulate ha }
  exact Amp.full_bound ha' hL hw (by simpa only [norm_mul,hb',one_mul] using hb)
