module

public import FreeNumerator.Logs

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


variable {ids : Finset ι} {Y₀ : ℕ → ι → Finset ℕ} {S : Finset ℕ}

theorem separate_chars (h : Separate N (box Q) ids Y₀) (S : Finset ℕ) :
    Separate N ((box Q).sigma (pool S)) ids (fun a j => Y₀ a.1 j) :=
  ⟨fun _ ha => h.interval _ (mem_sigma.mp ha).1,fun _ ha => h.uniq _ (mem_sigma.mp ha).1⟩

/-- The disjoint-interval large sieve for induced characters, directly for
a conductor window. Intervals may depend on the modulus. -/
theorem induced_band (p : Logs X Z) (hq : 0 ≤ Q) (hx : Q ≤ X)
    (hn : 1 ≤ N) (hnx : N ≤ X) (hf : 0 < F) (hd : 1 ≤ D) (hdx : D ≤ 2*X)
    (ht : ∀ f ∈ S, 0 < f ∧ F ≤ (f:ℝ) ∧ (f:ℝ) ≤ D)
    (h : Separate N (box Q) ids Y₀) (β : ℕ → ℂ) :
    ∑ q ∈ box Q, ∑ j ∈ ids, chare S β (Y₀ q j) q ≤
      Z^8*Q*(N/F+D)*l2 (box N) β^2 := by
  obtain ⟨i,hi,hu⟩ := p.depth hn (by linarith)
  have hz := p.pos
  have hn' := zero_lt_one.trans_le hn
  have hd' := zero_lt_one.trans_le hd
  let G (a : Σ q, DC q) (_ : ι) (n : ℕ) := a.2 n
  let B₀ := Z^5*Q*(N/F+D)
  have hb : 0 ≤ B₀ := by unfold B₀; positivity
  have hg : SelectedBound N ((box Q).sigma (pool S)) ids B₀ G := by
    intro z _ γ
    rw [sum_sigma]
    exact fixed_band p hq hx hn hf hd hdx ht γ
  have hh := disjoint_bound (separate_chars h S) hg hb hn'.le hi β
  rw [sum_sigma] at hh
  have he (q : ℕ) :
      ∑ j ∈ ids, chare S β (Y₀ q j) q =
      ∑ χ ∈ pool S q, ∑ j ∈ ids, ‖twistI β (Y₀ q j) χ‖^2 := by
    unfold chare; rw [sum_comm]
  simp_rw [he]
  refine hh.trans ?_
  have h2 := p.extra (by norm_num : (2:ℝ) ≤ 2^20)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg _) hz.le) hb)
      (sq_nonneg _)).trans (le_of_eq (by unfold B₀; ring))
