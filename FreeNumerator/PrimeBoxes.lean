module

public import FreeNumerator.DyadFactors

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace HB
variable {X L Q M N P D W Y K U H T x z α θ δ η ε Q₀ : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b ℓ i j r : ℕ} {I J : Finset ℕ}

def rest (z : ℝ) (w : Pattern j) (r : Slot j) : Fn :=
  ∏ s ∈ univ.erase r, factor z w s

theorem slot_count (j : ℕ) : Fintype.card (Slot j) = 2*(j+1) := by
  simp only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega

theorem product_row (z : ℝ) (j : ℕ) : (∏ i : Slot j, weight z i) = row z j := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  simp [weight,kind,free,row]

theorem decompose (z : ℝ) (j : ℕ) (hn : (n:ℝ) ≤ 2*x) :
    row z j n = ∑ w ∈ boxes x j, piece z w n := by
  rw [← product_row]
  exact split_all (weight z) hn

/-- Selecting all the boxes recovers the original arithmetic function. -/
theorem full_sequence (hk : 0 < k) (hx : 0 ≤ x) (hn : (n:ℝ) ≤ 2*x) :
    sequence x k (boxes x) n = ArithmeticFunction.vonMangoldt n := by
  rw [identity hk hx hn,sequence]
  exact sum_congr rfl fun j _ => by rw [decompose _ _ hn]

theorem take_free (z : ℝ) (w : Pattern j) {s : Slot j} {b : Bool} (h : kind s = some b) :
    piece z w = slice (w s) (free b) * rest z w s := by
  rw [piece,← prod_erase_mul _ _ (mem_univ s),mul_comm]
  simp only [rest,factor,weight,h]

theorem grid_card {ι : Type*} [Fintype ι] (Y : ℝ) :
    (grids ι Y).card = (dyads Y).card ^ Fintype.card ι := by
  rw [grids,Fintype.card_piFinset,prod_const,card_univ]

theorem box_count (hl : Scale X L) (hx : 0 ≤ x) (hy : 2*x ≤ X) (hj : j < k) :
    ((boxes x j).card:ℝ) ≤ L^(4*k) := by
  have hh : ((dyads (2*x)).card:ℝ) ≤ L^2 :=
    (Nat.cast_le.mpr card_image_le).trans (level_card hl (by positivity) hy)
  rw [boxes,grid_card,slot_count,Nat.cast_pow]
  calc
    _ ≤ (L^2)^(2*(j+1)) := pow_le_pow_left₀ (by positivity) hh _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hl.one (by omega)
