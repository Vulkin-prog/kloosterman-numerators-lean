module

public import FreeNumerator.Nodes

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
namespace Tree
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}
open Bands List4
variable {r : ℕ × Bool} {z : ℕ → Trial} {w : Trial} {V : ℝ} {S : Finset ℕ}
variable {A R F B E Z η ε ω δ μ θ Q₀ : ℝ}
variable {i j u l e p t : ℕ} {ι κ : Type*} {F : Type*} [AddCommMonoid F]
variable {S₀ : Finset ι} {T₀ : Finset κ} {A₀ : ι → κ → Finset ℕ}
    {f : ι → κ → ℕ → ℂ}

/-- Disjointness needed only for a fixed outer index. -/
structure Separate (Y : ℝ) (s : Finset ι) (t : Finset κ) (A : ι → κ → Finset ℕ) : Prop where
  interval : ∀ a ∈ s, ∀ b ∈ t, Segment Y (A a b)
  uniq : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ t, ∀ n ∈ A a b, n ∈ A a c → b = c

theorem sq_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ x ∈ s, f x‖^2 ≤ (s.card:ℝ) * ∑ x ∈ s, ‖f x‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans sum_sq_bound

theorem decompose_sq (hy : 0 ≤ Y) (hi : Segment Y I) (hd : Y ≤ (2:ℝ)^i) (g : ℕ → ℂ) :
    ‖∑ n ∈ I, g n‖^2 ≤
      ((i:ℝ)+1)*2 * ∑ l ∈ range (i+1), ∑ j ∈ nodes Y I l, ‖∑ n ∈ cell Y l j, g n‖^2 := by
  rw [decompose hy hi.sub hd]
  refine (sq_sum ..).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun l _ => (sq_sum ..).trans <| mul_le_mul_of_nonneg_right
    (by exact_mod_cast nodes_card hy hi l) (by positivity)

def masked (β : ℕ → ℂ) (V : Finset ℕ) (n : ℕ) := if n ∈ V then β n else 0

lemma mask_eq (β g : ℕ → ℂ) (hv : I ⊆ box Y) :
    ∑ n ∈ box Y, masked β I n * g n = ∑ n ∈ I, β n * g n := by
  simp only [masked,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hv]

lemma mask_l2 (β : ℕ → ℂ) (hv : I ⊆ box Y) :
    l2 (box Y) (masked β I) ^ 2 = ∑ n ∈ I, ‖β n‖^2 := by
  simp only [l2_sq,masked,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hv]

def SelectedBound (Y : ℝ) (s : Finset ι) (t : Finset κ) (B : ℝ) (g : ι → κ → ℕ → ℂ) :=
  ∀ (z : ι → κ), (∀ a ∈ s, z a ∈ t) → ∀ γ : ℕ → ℂ,
    ∑ a ∈ s, ‖∑ n ∈ box Y, γ n * g a (z a) n‖^2 ≤ B * l2 (box Y) γ ^ 2

theorem at_node (ha : Separate Y S₀ T₀ A₀) (hB : SelectedBound Y S₀ T₀ B f)
    (ht : T₀.Nonempty) (β : ℕ → ℂ) (i j : ℕ) :
    ∑ a ∈ S₀, ∑ b ∈ T₀ with j ∈ nodes Y (A₀ a b) i, ‖∑ n ∈ cell Y i j, β n*f a b n‖^2 ≤
      B * ∑ n ∈ cell Y i j, ‖β n‖^2 := by
  let c (a : ι) (b : κ) := ‖∑ n ∈ cell Y i j, β n*f a b n‖^2
  choose z hz hu using fun a => T₀.exists_max_image (c a) ht
  have hh := hB z (fun a _ => hz a) (masked β (cell Y i j))
  simp_rw [mask_eq β _ (sub_cell Y i j),mask_l2 β (sub_cell Y i j)] at hh
  refine le_trans (sum_le_sum (s := S₀) ?_) hh
  intro a h
  have hc : (T₀.filter (fun b => j ∈ nodes Y (A₀ a b) i)).card ≤ 1 := by
    refine card_le_one.mpr fun b hb v hv => ?_
    obtain ⟨hb,hj⟩ := mem_filter.mp hb
    obtain ⟨hv,hu'⟩ := mem_filter.mp hv
    obtain ⟨_,⟨n,hn⟩,hs,_⟩ := mem_filter.mp hj
    exact ha.uniq a h b hb v hv n (hs hn) ((mem_filter.mp hu').2.2.1 hn)
  exact (sum_pos_bound (fun b hb => hu a b (mem_filter.mp hb).1)).trans
    (mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hc))

theorem at_level (ha : Separate Y S₀ T₀ A₀) (hB : SelectedBound Y S₀ T₀ B f)
    (ht : T₀.Nonempty) (hy : 0 ≤ Y) (β : ℕ → ℂ) (i : ℕ) :
    ∑ a ∈ S₀, ∑ b ∈ T₀, ∑ j ∈ nodes Y (A₀ a b) i, ‖∑ n ∈ cell Y i j, β n*f a b n‖^2 ≤
      B*l2 (box Y) β^2 := by
  have he (a : ι) :
      ∑ b ∈ T₀, ∑ j ∈ nodes Y (A₀ a b) i, ‖∑ n ∈ cell Y i j, β n*f a b n‖^2 =
      ∑ j ∈ axis i, ∑ b ∈ T₀ with j ∈ nodes Y (A₀ a b) i, ‖∑ n ∈ cell Y i j, β n*f a b n‖^2 := by
    simp only [nodes,sum_filter,mem_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => by simp [hj]
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => at_node ha hB ht β i j)).trans ?_
  rw [← mul_sum,sum_level hy,l2_sq]

/-- An abstract square bound with a fixed input implies the disjoint-interval
version, losing at most twice the square of the number of levels. -/
theorem disjoint_bound (ha : Separate Y S₀ T₀ A₀) (hB : SelectedBound Y S₀ T₀ B f)
    (hb : 0 ≤ B) (hy : 0 ≤ Y) (hd : Y ≤ (2:ℝ)^i) (β : ℕ → ℂ) :
    ∑ a ∈ S₀, ∑ b ∈ T₀, ‖∑ n ∈ A₀ a b, β n*f a b n‖^2 ≤
      2*((i:ℝ)+1)^2 * B*l2 (box Y) β^2 := by
  rcases T₀.eq_empty_or_nonempty with h|ht
  · rw [h]; simp only [sum_empty,sum_const_zero]; positivity
  have e (a : ι) (h : a ∈ S₀) :
      ∑ b ∈ T₀, ‖∑ n ∈ A₀ a b, β n*f a b n‖^2 ≤
      ((i:ℝ)+1)*2 * ∑ l ∈ range (i+1), ∑ b ∈ T₀, ∑ j ∈ nodes Y (A₀ a b) l,
        ‖∑ n ∈ cell Y l j, β n*f a b n‖^2 := by
    rw [sum_comm (s := range (i+1)),mul_sum]
    exact sum_le_sum fun b hb => decompose_sq hy (ha.interval a h b hb) hd _
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum,sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_pos_bound (fun l _ =>
    at_level ha hB ht hy β l)) (by positivity)) ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem disjoint_height (ha : Separate Y S₀ T₀ A₀) (hB : SelectedBound Y S₀ T₀ B f)
    (hb : 0 ≤ B) (hL : Scale X L) (hy : 1 ≤ Y) (hx : Y ≤ X) (β : ℕ → ℂ) :
    ∑ a ∈ S₀, ∑ b ∈ T₀, ‖∑ n ∈ A₀ a b, β n*f a b n‖^2 ≤
      L^5 * B*l2 (box Y) β^2 := by
  obtain ⟨i,hi,hl⟩ := depth hL hy hx
  refine (disjoint_bound ha hB hb (by linarith) hi β).trans ?_
  have h2 : 2 ≤ L := hL.extra (by norm_num)
  have he : 2*((i:ℝ)+1)^2 ≤ L^5 :=
    le_trans (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg _) hL.pos.le)
      (by exact le_of_eq (by ring))
  gcongr
