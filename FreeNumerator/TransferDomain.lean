module

public import FreeNumerator.ExactMesh
public import FreeNumerator.Margin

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


/-- The sum C_q(F) with all low conductors subtracted. -/
def Csum (z : Data) (u : Region) (F : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * chiDelta F q (z.c q) (m*n))

/-- The additive tail, with no Ramanujan subtraction. -/
def Hsum (z : Data) (u : Region) (D : ℝ) (q : ℕ) :=
  domain z.β (u.I q) (u.J q) (u.h q)
    (fun m n => z.α q m * upper D q (z.c q) m n)

theorem domain_sub (z : Data) (u : Region) (F D : ℝ) (q : ℕ) :
    Csum z u F q - Hsum z u D q =
      domain z.β (u.I q) (u.J q) (u.h q) (errorKernel q (z.c q) F D (z.α q)) := by
  simp only [Csum,Hsum,domain,errorKernel,mul_sub,sum_sub_distrib]

theorem Range.compare (h : Range X M N Q W) (p : Logs X Z) (r : Cuts M N W F K D)
    (hdx : D ≤ 2*X) (hz : z.Ok M N Q) {u : Region} (hu : u.Ok M N Q) :
    rms Q (fun q => Csum z u F q - Hsum z u D q) ≤
      Z^8*(M*N)*√(rate N W F D) := by
  have hm := h.mp; have hn := h.np
  obtain ⟨i,hi,hl⟩ := p.depth (by linarith [h.m] : 1 ≤ 2*M) (by linarith [h.mx])
  have he (q : ℕ) (hq : q ∈ box Q) :
      Csum z u F q - Hsum z u D q =
      (u.base M).cost z F D q + ∑ l ∈ range i, (u.sub M l).cost z F D q := by
    rw [domain_sub,exact_mesh hm.le (hu.second _ hq) hi]
    simp only [Layer.cost,Region.base,Region.sub,sum_singleton,Mesh.layer,Mesh.step]
  have hb := h.pay_layer p r hdx hz (base_ok hu)
  have hc := sum_pos_bound (S := range i)
    (fun l _ => h.pay_layer p r hdx hz (sub_ok hu hm.le l))
  rw [card_range] at hc
  rw [rms_congr he]
  refine (rms_add ..).trans ((add_le_add hb ((rms_sum ..).trans hc)).trans ?_)
  have hz' := p.pos
  have hp : 0 ≤ price Z M N W F D := by unfold price; positivity
  calc
    _ = 4*((i:ℝ)+1)*price Z M N W F D := by ring
    _ ≤ Z*Z*price Z M N W F D := by gcongr; exact p.extra (by norm_num)
    _ = _ := by unfold price; ring

def weight (M Q : ℝ) := max 1 (Q/M)
def logarithm (X : ℝ) := 2^21 * Real.log (2*X)

lemma logarithm_logs (hx : 1 ≤ X) : Logs X (logarithm X) := by
  have h : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hh
    linarith
  have hv := h.trans (Real.log_le_log (by norm_num) (by linarith : 2 ≤ 2*X))
  refine ⟨hx,?_,?_⟩ <;> unfold logarithm <;> linarith

theorem standardRange (hm : 1 ≤ M) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hx : Q ≤ M*N) :
    Range (M*N) M N Q (weight M Q) := by
  have hp := zero_lt_one.trans_le hm
  refine ⟨hm,hn,hq,le_max_left ..,?_,le_mul_of_one_le_right hp.le hn,
    le_mul_of_one_le_left (zero_le_one.trans hn) hm,hx⟩
  rw [mul_comm,← div_le_iff₀ hp]
  exact le_max_right ..

/-- A stronger comparison with explicit logarithmic exponent, under
direct inequalities on F and the ratio of the two scales. -/
theorem transfer (h : Range X M N Q W) (r : Cuts M N W F K D) (hx : 1 ≤ X)
    (hdx : D ≤ 2*X) (hz : z.Ok M N Q) {u : Region} (hu : u.Ok M N Q) :
    rms Q (fun q => Csum z u F q - Hsum z u D q) ≤
    logarithm X ^ 8 * (M*N) * √(1/F + W*(D/N)) :=
  h.compare (logarithm_logs hx) r hdx hz hu
