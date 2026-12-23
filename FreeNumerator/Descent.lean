module

public import FreeNumerator.Maximum
public import FreeNumerator.Lower
public import FreeNumerator.Dyads

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real
namespace Lift
variable {Q N W Y D X L : ℝ} {β : ℕ → ℂ} {q a d v g : ℕ} {I : Finset ℕ}


open ArithmeticFunction
open scoped Moebius

def step (β : ℕ → ℂ) (I : Finset ℕ) (d v g : ℕ) :=
  ∑ n ∈ I with g ∣ n, β n * recPhase d (v:ZMod d) n

def choices (q a : ℕ) (N : ℝ) :=
  (q.gcd a).divisors.filter (fun g : ℕ => (g:ℝ) ≤ 2*N ∧ g.Coprime (denom q a))

theorem sieve (hq : 0 < q) (a : ℕ) (hi : Segment N I) (hn : 0 ≤ N) (β : ℕ → ℂ) :
    Ksum β q a I =
      ∑ g ∈ choices q a N, (μ g:ℂ) * step β I (denom q a) (numer q a) g := by
  have he : Ksum β q a I = ∑ n ∈ I with n.Coprime (q.gcd a),
      β n * recPhase (denom q a) (numer q a) n := by
    simp only [Ksum,Int.cast_natCast,denom_phase hq,sum_filter,mul_ite,mul_zero]
  rw [he,sieve_identity (Nat.gcd_pos_of_pos_left a hq)]
  symm
  refine sum_subset (filter_subset ..) fun g hg hh => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun n hm => ?_)
  obtain ⟨hm,hg'⟩ := mem_filter.mp hm
  have ht := (Nat.cast_le.mpr <| Nat.le_of_dvd (pos_box (hi.sub hm)) hg').trans
    (le_box hn (hi.sub hm))
  have hc : ¬n.Coprime (denom q a) := fun hc => hh
    (mem_filter.mpr ⟨hg,ht,Nat.Coprime.of_dvd_left hg' hc⟩)
  rw [recPhase,ite_eq_right hc,mul_zero]

theorem step_bound (hd : 0 < d) (hg : 0 < g) (hc : g.Coprime d) (hv : v.Coprime d)
    (hi : Segment N I) (hn : 0 ≤ N) (β : ℕ → ℂ) :
    ‖(μ g:ℂ) * step β I d v g‖ ≤ unitMax (restrictSeq β g) (N/g) d := by
  let : NeZero d := ⟨hd.ne'⟩
  let z := (v:ZMod d)*(g:ZMod d)⁻¹
  have hz : z.val.Coprime d := (isUnit_iff_coprime ..).mp (by
    rw [natCast_zmod_val]; exact (unit_nat hv).mul (unit_inv (unit_nat hc)))
  have he : step β I d v g = Ksum (restrictSeq β g) d z.val (shrink N I g) := by
    rw [step,sum_shrink hi.sub hn hg]
    simp only [rescale_phase hd hc,restrictSeq,Ksum,z,Int.cast_natCast]
  rw [norm_mul,he]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans
    (Maximum.bound (p := (·.Coprime d)) _ z.val_lt hz (hi.shrink hn hg))

def cost (β : ℕ → ℂ) (N : ℝ) (g d : ℕ) := unitMax (restrictSeq β g) (N/g) d ^ 2

lemma cost_nn (β : ℕ → ℂ) (N : ℝ) (g d : ℕ) : 0 ≤ cost β N g d := sq_nonneg _

theorem point (hL : Scale X L) (hq : 0 < q) (hx : (q:ℝ) ≤ X) (ha : a < q)
    (hi : Segment N I) (hn : 0 ≤ N) (β : ℕ → ℂ) :
    ‖Ksum β q a I‖^2 ≤ L * ∑ g ∈ choices q a N, cost β N g (denom q a) := by
  have hl := hL.pos
  have hc : ((choices q a N).card : ℝ) ≤ L := (Nat.cast_le.mpr <| card_filter_le ..).trans
    (hL.divisors ((Nat.cast_le.mpr <| Nat.gcd_le_left a hq).trans hx))
  rw [sieve hq a hi hn]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    (sum_sq_bound.trans (mul_le_mul hc ?_ (by positivity) hl.le))
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hg,_,hc⟩ := mem_filter.mp hg
  exact pow_le_pow_left₀ (norm_nonneg _) (step_bound (den_pos hq a) (Nat.pos_of_mem_divisors hg)
    hc (unit_iff.mp (num_unit ha)).2 hi hn β) _

lemma choice_dvd (h : g ∈ choices q a N) : g * denom q a ∣ q :=
  (mul_dvd_mul_right (Nat.mem_divisors.mp (mem_filter.mp h).1).1 (denom q a)).trans
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left q a)).dvd

def piece (β : ℕ → ℂ) (N W : ℝ) (g q : ℕ) :=
  ∑ d ∈ box W, if g*d ∣ q then cost β N g d else 0

lemma piece_nn (β : ℕ → ℂ) (N W : ℝ) (g q : ℕ) :
    0 ≤ piece β N W g q :=
  sum_nonneg fun _ _ => ite_nonneg (cost_nn ..) le_rfl

theorem descend (hL : Scale X L) (hp : 0 ≤ Q) (hx : 2*Q ≤ X) (hq : q ∈ box Q)
    (hn : 0 ≤ N) (D : ℝ) (β : ℕ → ℂ) :
    freeMax β N D q ^ 2 ≤ L * ∑ g ∈ upto (2*N),
      ∑ W ∈ cover D (2*Q/g), piece β N W g q := by
  have hh := pos_box hq
  have hl := le_box hp hq
  have hnn (g : ℕ) (_ : g ∈ upto (2*N)) :
      0 ≤ ∑ W ∈ cover D (2*Q/g), piece β N W g q :=
    sum_nonneg fun W _ => piece_nn ..
  unfold freeMax
  rcases Maximum.cases β N q (fun a => D ≤ (denom q a : ℝ)) with h|⟨a,ha,hd,I,hi,h⟩
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hL.pos.le (sum_nonneg hnn)
  rw [h]
  refine (point hL hh (hl.trans hx) ha hi hn β).trans
    (mul_le_mul_of_nonneg_left ?_ hL.pos.le)
  refine le_trans (sum_le_sum (s := choices q a N) ?_)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun g hg _ => hnn g hg))
  · intro g hg
    have hg' := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
    have hb : (denom q a : ℝ) ≤ 2*Q/g := by
      rw [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_mul]
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hh (choice_dvd hg))).trans hl
    obtain ⟨W,hw,hm⟩ := cover_mem (den_pos hh a) hd hb
    refine le_trans ?_ (single_le_sum (f := fun W => piece β N W g q) (fun _ _ => piece_nn ..) hw)
    unfold piece
    refine le_trans ?_ (single_le_sum (fun d _ => ite_nonneg (cost_nn ..) le_rfl) hm)
    rw [ite_eq_left (choice_dvd hg)]
  · intro g hg
    exact (mem_upto (by positivity)).mpr
      ⟨Nat.pos_of_mem_divisors (mem_filter.mp hg).1,(mem_filter.mp hg).2.1⟩

theorem piece_sum (hp : 0 < Q) (hw : 0 < W) (hg : 0 < g) (β : ℕ → ℂ) (N : ℝ) :
    ∑ q ∈ box Q, piece β N W g q ≤ 2*Q/(g*W)*∑ d ∈ box W, cost β N g d := by
  unfold piece
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (cost_nn ..)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h := multiples_bound (fun q hq => ⟨pos_box hq,le_box hp.le hq⟩)
    (by positivity) (Nat.mul_pos hg (pos_box hd))
  rw [Nat.cast_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mem_box hw.le).mp hd).1.le (Nat.cast_nonneg g)) (Nat.cast_nonneg _)) h
