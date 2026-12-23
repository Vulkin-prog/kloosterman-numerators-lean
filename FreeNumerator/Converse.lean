module

public import FreeNumerator.Probe

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Weights
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}
open FreeNumerator.Conduct
variable {u : Region} {z : Data} {α : ℕ → ℂ} {ξ₀ : ℕ → ℝ} {mode : Bool}
open DirichletCharacter
variable {t P₀ : ℝ} {χ : DC q} {ψ : DC f}



variable {C ρ : ℝ}

lemma probe_log (hx : 16 ≤ X) (hq : (q:ℝ) ≤ ell X^C) :
    (q:ℝ)*√(q:ℝ) ≤ ell X^(3*C/2) := by
  have hl := ell_pos hx
  refine (mul_le_mul hq (sqrt_le_sqrt hq) (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [sqrt_eq_rpow,← rpow_mul (by positivity),← rpow_add hl]
  congr 1; ring

lemma within (hr : Distribution M N Q₀ ε) (ht : 1 ≤ T)
    (h : Probes M N Q₀ β (T*(M*N)/ell (M*N)^(A+3*C/2)))
    (hu : q ∈ upto Q₀) (hm : 2*q ≤ M) (hq : (q:ℝ) ≤ ell (M*N)^C)
    (hχ : χ ≠ 1) (hi : Segment N I) :
    ‖twistI β I χ‖ ≤ 2*T/ell (M*N)^A*N := by
  have hl := ell_pos hr.x
  have hp := hr.xp
  have ht' := zero_lt_one.trans_le ht
  have hb : 0 ≤ T*(M*N)/ell (M*N)^(A+3*C/2) := by positivity
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hr.m)
  refine (h.character hb hu hm hχ hi).trans ?_
  rw [mul_assoc (2:ℝ) (q:ℝ)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (probe_log hr.x hq) (by norm_num : (0:ℝ) ≤ 2)) hb).trans_eq ?_
  rw [rpow_add hl]
  field_simp

lemma outside (hr : Distribution M N Q₀ ε) (he : 0 ≤ ε)
    (hrho : (M*N)^ρ ≤ Q₀) (hq : 0 < q) (hqc : (q:ℝ) ≤ ell (M*N)^C)
    (hs : ¬(q ∈ upto Q₀ ∧ 2*(q:ℝ) ≤ M)) :
    (M*N)^min ρ (37/76:ℝ) ≤ 2*ell (M*N)^C := by
  have hq' := (mem_upto hr.qp.le (x := q))
  by_cases hv : q ∈ upto Q₀
  · have hm := (hr.room he).mmin
    refine (rpow_le_rpow_of_exponent_le hr.xgt.le (min_le_right ..)).trans (hm.trans ?_)
    have hh : ¬ 2*(q:ℝ) ≤ M := fun h => hs ⟨hv,h⟩
    linarith
  · have hh : ¬(q:ℝ) ≤ Q₀ := fun h => hv (hq'.mpr ⟨hq,h⟩)
    refine (rpow_le_rpow_of_exponent_le hr.xgt.le (min_le_left ..)).trans (hrho.trans ?_)
    linarith [hr.qp]

lemma small_scale (hx : 16 ≤ X) (hh : ell X^(A+C) ≤ K*X^θ)
    (hK : 1 ≤ K) (h : X^θ ≤ 2*ell X^C) :
    2 ≤ 4*K /ell X^A := by
  have hl := ell_pos hx
  have he := hh.trans (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ K))
  rw [rpow_add hl] at he
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < ell X^C by positivity)
  linarith

lemma crude_twist (hn : 0 ≤ N) (hi : Segment N I) (hb : l2 (box N) β ≤ √N)
    (χ : DC q) : ‖twistI β I χ‖ ≤ 2*N := by
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (mass_l1 hn hi.sub hb))
  exact fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)


/-- Only the rational tests are needed for necessity. The bound also
covers all small values of X, before whole periods become available. -/
theorem to_SW (hrho : 0 < ρ) (ha : 0 < A) (hc : 0 < C) (ht : 1 ≤ T) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {M N Q₀ ε : ℝ} {β : ℕ → ℂ},
      Distribution M N Q₀ ε → 0 ≤ ε → l2 (box N) β ≤ √N →
      (M*N)^ρ ≤ Q₀ → Probes M N Q₀ β (T*(M*N)/ell (M*N)^(A+3*C/2)) →
      SW N (ell (M*N)^C) (D/ell (M*N)^A) β := by
  obtain ⟨K,hK,hh⟩ := ell_power (add_pos ha hc) (lt_min hrho (by norm_num : (0:ℝ) < 37/76))
  refine ⟨max (2*T) (4*K),le_max_of_le_left (by linarith),?_⟩
  intro M N Q₀ ε β hr he hb hx h q hp hq χ hχ I hi
  have hn := zero_le_one.trans hr.n
  have hl := ell_pos hr.x
  by_cases hu : q ∈ upto Q₀ ∧ 2*(q:ℝ) ≤ M
  · exact (within hr ht h hu.1 hu.2 hq hχ hi).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)) hn)
  · have hh' := small_scale hr.x (hh _ hr.x) hK (outside hr he hx hp hq hu)
    exact (crude_twist hn hi hb χ).trans (mul_le_mul_of_nonneg_right
      (hh'.trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))) hn)

structure Sample where
  M : ℝ
  N : ℝ
  Q₀ : ℝ
  β : ℕ → ℂ

variable {ι : Type*}

def UniformSW (w : ι → Sample) :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, SW (w i).N (ell ((w i).M*(w i).N)^C)
      (D/ell ((w i).M*(w i).N)^A) (w i).β

def UniformPure (w : ι → Sample) :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, PureBound (w i).M (w i).N (w i).Q₀ (w i).β
      (D*((w i).M*(w i).N)/ell ((w i).M*(w i).N)^A)

def UniformProbes (w : ι → Sample) :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, Probes (w i).M (w i).N (w i).Q₀ (w i).β
      (D*((w i).M*(w i).N)/ell ((w i).M*(w i).N)^A)

/-- Corollary 12.2, with a second equivalent statement requiring only
one class and a finite list of rational frequencies at each modulus. -/
theorem cor_12_2 {w : ι → Sample} (he : 0 < ε) (hr : 0 < ρ)
    (h : ∀ i, Distribution (w i).M (w i).N (w i).Q₀ ε ∧
      l2 (box (w i).N) (w i).β ≤ √(w i).N ∧ ((w i).M*(w i).N)^ρ ≤ (w i).Q₀) :
    (UniformSW w ↔ UniformPure w) ∧ (UniformSW w ↔ UniformProbes w) := by
  have a : UniformSW w → UniformPure w := by
    intro hs A ha
    obtain ⟨T,ht,ht'⟩ := hs (3*order A) (moduli A) (mods_pos ha).2 (mods_pos ha).1
    obtain ⟨C,hc,hc'⟩ := from_SW he ha (zero_le_one.trans ht)
    exact ⟨C,hc,fun i => hc' (h i).1 (h i).2.1 (ht' i)⟩
  have b : UniformPure w → UniformProbes w := by
    intro hp A ha
    obtain ⟨D,hd,hd'⟩ := hp A ha
    exact ⟨D,hd,fun i => (hd' i).probes (h i).1.m (h i).1.q⟩
  have c : UniformProbes w → UniformSW w := by
    intro hp A C ha hc
    obtain ⟨T,ht,ht'⟩ := hp (A+3*C/2) (by positivity)
    obtain ⟨D,hd,hd'⟩ := to_SW hr ha hc ht
    exact ⟨D,hd,fun i => hd' (h i).1 he.le (h i).2.1 (h i).2.2 (ht' i)⟩
  exact ⟨⟨a,c ∘ b⟩,⟨b ∘ a,c⟩⟩

