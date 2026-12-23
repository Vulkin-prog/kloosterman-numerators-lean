module

public import FreeNumerator.MeanLift

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ} {g f s i j : ℕ}


namespace Logs
variable (p : Logs X Z)
include p

theorem lengths : ((levels (2*X)).card:ℝ) ≤ Z := by
  have hh : 1 ≤ 2*X := by linarith [p.x]
  rw [levels,card_range,Nat.cast_add,Nat.cast_ofNat]
  linarith [p.log,Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (log_nonneg hh)),log_nonneg hh]

theorem depth (hy : 1 ≤ Y) (hx : Y ≤ 2*X) :
    ∃ i : ℕ, Y ≤ (2:ℝ)^i ∧ ((i:ℝ)+1) ≤ Z := by
  obtain ⟨j,hj,_,hh⟩ := exists_level hy hx
  refine ⟨j+1,by rw [pow_succ']; exact hh.le,?_⟩
  have hb := p.lengths
  rw [levels,card_range] at hb
  refine le_trans ?_ hb
  exact_mod_cast (show j+1+1 ≤ ⌊2*Real.log (2*X)⌋₊+2 from mem_range.mp hj)

theorem cover_size (D : ℝ) (hy : 1 ≤ Y) (hx : Y ≤ 2*X) :
    ((cover D Y).card:ℝ) ≤ Z := by
  refine le_trans (Nat.cast_le.mpr <| (card_filter_le ..).trans card_image_le)
    (le_trans ?_ p.lengths)
  rw [levels,levels,card_range,card_range]
  have hp := zero_lt_one.trans_le hy
  exact Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (log_le_log hp hx) (by norm_num))) _)

theorem extra {c : ℝ} (hc : c ≤ 2^20) : c ≤ Z := hc.trans p.big

end Logs

namespace Conduct

lemma chare_cover {T : Finset ℕ} (ht : ∀ f ∈ T, 0 < f ∧ F ≤ (f:ℝ) ∧ (f:ℝ) ≤ D)
    (β : ℕ → ℂ) (I : Finset ℕ) (q : ℕ) :
    chare T β I q ≤ ∑ R ∈ cover F D, chare (box R) β I q := by
  have he (U : Finset ℕ) :
      chare U β I q = ∑ χ : DC q, if χ.conductor ∈ U then ‖twistI β I χ‖^2 else 0 := by
    rw [chare,pool,sum_filter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun χ _ => ?_
  split
  · rename_i h
    obtain ⟨hp,hf,hd⟩ := ht _ h
    obtain ⟨R,hr,hb⟩ := cover_mem hp hf hd
    exact le_trans (le_of_eq (ite_eq_left hb).symm)
      (single_le_sum (f := fun x => if χ.conductor ∈ box x then ‖twistI β I χ‖^2 else 0)
        (fun _ _ => by split <;> positivity) hr)
  · exact sum_nonneg fun _ _ => by split <;> positivity

theorem fixed_band (p : Logs X Z) (hq : 0 ≤ Q) (hx : Q ≤ X)
    (hn : 1 ≤ N) (hf : 0 < F) (hd : 1 ≤ D) (hdx : D ≤ 2*X)
    {T : Finset ℕ} (ht : ∀ f ∈ T, 0 < f ∧ F ≤ (f:ℝ) ∧ (f:ℝ) ≤ D) (β : ℕ → ℂ) :
    ∑ q ∈ box Q, chare T β (box N) q ≤
      Z^5 * Q * (N/F + D) * l2 (box N) β^2 := by
  have hz := p.pos
  have hn' := zero_lt_one.trans_le hn
  have hd' := zero_lt_one.trans_le hd
  refine (sum_le_sum (s := box Q) fun q _ => chare_cover ht β (box N) q).trans ?_
  rw [sum_comm]
  have hb (R : ℝ) (hr : R ∈ cover F D) :
      ∑ q ∈ box Q, chare (box R) β (box N) q ≤ Z^4*Q*(N/F+D)*l2 (box N) β^2 := by
    have hr' := cover_pos hr
    obtain ⟨hv,hu⟩ := (mem_filter.mp hr).2
    refine (one_dyad p hq hx hr' (by linarith) β).trans ?_
    have he : N/R ≤ 2*(N/F) := by field_simp; nlinarith
    have hk : 112*(N/R)+32*R ≤ Z*(N/F+D) := by
      have hh := p.extra (by norm_num : (224:ℝ) ≤ 2^20)
      nlinarith [show 0 ≤ N/F by positivity]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      _ = Z^3*Q*(112*(N/R)+32*R) := by field_simp; ring
      _ ≤ Z^3*Q*(Z*(N/F+D)) := by gcongr
      _ = _ := by ring
  exact (sum_pos_bound hb).trans ((mul_le_mul_of_nonneg_right
    (p.cover_size F hd hdx) (by positivity)).trans (le_of_eq (by ring)))
