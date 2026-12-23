module

public import FreeNumerator.LongRate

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


variable {ι : Type*} {R₀ : ℕ → ι → Prop} {g : ℕ → ι → ℂ}

def measureQ (Q : ℝ) (f : ℕ → ℝ) := √(Q * ∑ q ∈ box Q, f q ^ 2)
def envelope (R : ℕ → ι → Prop) (f : ℕ → ι → ℂ) (q : ℕ) :=
  sSup {x : ℝ | ∃ w, R q w ∧ x = ‖f q w‖}

theorem measureQ_rms (hq : 0 ≤ Q) (f : ℕ → ℂ) :
    measureQ Q (fun q => ‖f q‖) = rms Q f := sqrt_mul hq _

theorem measureQ_mono (hq : 0 ≤ Q) {f g : ℕ → ℝ}
    (hf : ∀ q ∈ box Q, 0 ≤ f q) (h : ∀ q ∈ box Q, f q ≤ g q) :
    measureQ Q f ≤ measureQ Q g :=
  sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum
    fun _ hi => pow_le_pow_left₀ (hf _ hi) (h _ hi) _) hq)

theorem envelope_nn (R : ℕ → ι → Prop) (f : ℕ → ι → ℂ) (q : ℕ) :
    0 ≤ envelope R f q := Real.sSup_nonneg (by rintro x ⟨w,_,rfl⟩; exact norm_nonneg _)

theorem envelope_sq (S : Finset ℕ) (hR : ∀ q, ∃ w, R₀ q w)
    (h : ∀ z : ℕ → ι, (∀ q ∈ S, R₀ q (z q)) → ∑ q ∈ S, ‖g q (z q)‖^2 ≤ B) :
    ∑ q ∈ S, envelope R₀ g q ^ 2 ≤ B := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨a,_⟩ := hR 1
    simpa using h (fun _ => a) (by simp)
  | @insert q S hq ih =>
    have he (v : ι) (hv : R₀ q v) :
        ‖g q v‖^2 ≤ B - ∑ i ∈ S, envelope R₀ g i ^ 2 := by
      rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      apply ih
      intro z hz
      let y := Function.update z q v
      have hh := h y (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hs
        · simpa [y] using hv
        · simpa [y,ne_of_mem_of_not_mem hs hq] using hz i hs)
      have hi : ∑ i ∈ S, ‖g i (y i)‖ ^ 2 = ∑ i ∈ S, ‖g i (z i)‖ ^ 2 :=
        sum_congr rfl fun i hi' => by
          rw [show y i = z i from Function.update_of_ne (ne_of_mem_of_not_mem hi' hq) _ _]
      rw [sum_insert hq,hi,show y q = v by simp [y],add_comm] at hh
      exact le_sub_iff_add_le.mpr hh
    obtain ⟨a,ha⟩ := hR q
    rw [sum_insert hq,← le_sub_iff_add_le,← le_sqrt (envelope_nn ..) ((sq_nonneg _).trans (he a ha))]
    apply Real.sSup_le _ (sqrt_nonneg _)
    rintro x ⟨v,hv,rfl⟩
    exact le_sqrt_of_sq_le (he v hv)

theorem measureQ_envelope (hq : 0 < Q) (hb : 0 ≤ B)
    (hR : ∀ q, ∃ w, R₀ q w) (h : ∀ z : ℕ → ι, (∀ q ∈ box Q, R₀ q (z q)) →
      rms Q (fun q => g q (z q)) ≤ B) :
    measureQ Q (envelope R₀ g) ≤ B := by
  refine (sqrt_le_iff).mpr ⟨hb,?_⟩
  rw [mul_comm,← le_div_iff₀ hq]
  refine envelope_sq _ hR fun z hz => ?_
  have he := pow_le_pow_left₀ (rms_nn ..) (h z hz) 2
  rw [rms_sq hq.le,mul_comm Q,← le_div_iff₀ hq] at he
  exact he

def plainTrial : Trial := ⟨1,0,∅,∅⟩
lemma plain_ok (M N : ℝ) (q : ℕ) : plainTrial.Ok M N q :=
  ⟨Nat.coprime_one_left _,Segment.empty _,Segment.empty _⟩

def twistedMax (M N : ℝ) (β : ℕ → ℂ) :=
  envelope (fun q (w : Trial) => w.Ok M N q) fun q w =>
    rectangle β w.I w.J (residual M (cutoff (M*N)) w.ξ q w.c)

/-- Theorem 1.2(i), with the supremum taken before the sum of squares. -/
theorem thm_1_2_i (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M N Q : ℝ}, 1 ≤ M → 1 ≤ N → 16 ≤ M*N →
      (M*N)^(37/76:ℝ) ≤ M → M ≤ Q → Q^69 ≤ M^54*N^16 →
      ∀ β : ℕ → ℂ, l2 (box N) β ≤ √N →
        measureQ Q (twistedMax M N β) ≤ C*(M*N)^(1+η)*triRate Q M N := by
  obtain ⟨C,hC,h⟩ := Scale.stretch (2*80) 19 (by decide) hη
  refine ⟨C,hC,fun {M N Q} hm hn hx hh hq hb β hβ => ?_⟩
  have ht := tri_of_min hm hn hq hh hb
  have hp := mul_pos ht.mp ht.np; have he := ht.ep
  have hx' : 2 ≤ M*N := by linarith
  obtain ⟨L,hL,hb'⟩ := h _ hx'
  rw [pow_mul] at hL
  apply measureQ_envelope ht.qp (by positivity) (fun q => ⟨plainTrial,plain_ok ..⟩)
  intro z hz
  refine (tri_uniform ht hx' hL hz hβ).trans ?_
  rw [rpow_add hp,rpow_one,mul_comm (M*N) ((M*N)^η),← mul_assoc C]
  gcongr
