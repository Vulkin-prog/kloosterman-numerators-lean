module

public import FreeNumerator.BoundaryExample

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



/-- No positive improvement on the conductor exponent is possible
even with a fixed, arbitrarily large logarithmic loss. The length and
level are all the same, ε=1/138 and η=1/320. The intervals are rectangles
and the two coefficient sequences are identical and 1-bounded. -/
theorem sharpness {κ : ℝ} (hk : 0 < κ) (hb : 0 < B) (ht : 0 < T) (X₀ : ℝ) :
    ∃ (M F A : ℝ) (z : Data) (u : Region),
      X₀ < M*M ∧ Distribution M M M (1/138) ∧
      1 ≤ F ∧ F ≤ (M*M)^(1/64:ℝ) ∧ Valid false M M M A z u ∧
      (∀ r, z.α r = z.β) ∧ (∀ n, ‖z.β n‖ ≤ 1) ∧
      T*(M*M)*(A*(M*M)^(-omega0 M M M+1/320) + ell (M*M)^B/F^(1/2+κ)) <
        cost z u M F := by
  let e := min (1/640) (κ/2560)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/640 := min_le_left ..
  have he'' : 2560*e ≤ κ := by linarith [show e ≤ κ/2560 from min_le_right ..]
  obtain ⟨K,hK,hh⟩ := ell_power hb he
  have hp := zero_lt_one.trans_le hK
  obtain ⟨r,hr⟩ := exists_nat_gt (max (max X₀ 4) ((16*T*(1+K))^e⁻¹))
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes r
  replace hr := hr.trans_le (show (r:ℝ) ≤ q by exact_mod_cast hq)
  rw [max_lt_iff,max_lt_iff] at hr
  have h4 : 4 ≤ q := by exact_mod_cast hr.1.2.le
  let : NeZero q := ⟨hq'.ne_zero⟩
  obtain ⟨χ,hχ⟩ := some_character hq' (by omega)
  let M := (size q:ℝ)
  obtain ⟨hm,hx,hf,hf',ha⟩ := design h4 (show M*M = _ from rfl)
  obtain ⟨hD,hδ⟩ := balanced_edge hm
  have hQ : (q:ℝ) ≤ M := by linarith [show 2*(q:ℝ) ≤ M from size_le h4,hr.1.2]
  have hL := (rpow_inv_lt_iff_of_pos (by positivity) hD.xp.le he).mp (hr.2.trans_le hx)
  refine ⟨M,(q:ℝ)/2,√(q:ℝ),repeated χ,testBox M M q,hr.1.1.trans_le hx,hD,
    by linarith [hr.1.2],hf'.trans (rpow_le_rpow_of_exponent_le hD.xgt.le (by norm_num)),
    permitted χ M (size q) (size q),fun _ => rfl,signal_bound χ,?_⟩
  rw [hδ,show (-(1/160:ℝ)+1/320) = -(1/320:ℝ) by norm_num]
  exact (cheaper hD.x he he' he'' hK ht (hh _ hD.x) hL hf hf' ha).trans_le
    (sharp_price hq' hχ (size_le h4) (size_le h4) hQ)

