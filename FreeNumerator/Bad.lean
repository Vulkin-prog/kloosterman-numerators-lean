module

public import FreeNumerator.Diagonal

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 Real
namespace Amp
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {s t u v n : ℕ} {lam β : ℕ → ℂ}


theorem excluded (h : Stage d P X Q N H U R) (hu : u ∈ P) (hv : v ∈ P)
    (hbad : bad s t u v) (hne : u ≠ v) (hnd : ¬u ∣ s*t) : v ∣ s*t := by
  by_contra hv'
  have pu := h.amp.prime u hu
  have pv := h.amp.prime v hv
  obtain ⟨hus,hut⟩ := Nat.coprime_mul_iff_right.mp (pu.coprime_iff_not_dvd.mpr hnd)
  obtain ⟨hvs,hvt⟩ := Nat.coprime_mul_iff_right.mp (pv.coprime_iff_not_dvd.mpr hv')
  exact hbad.2 ⟨hus,hut,hvs,hvt,(Nat.coprime_primes pu pv).mpr hne⟩

theorem bad_card (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hs : s ∈ box Q) (ht : t ∈ box Q) :
    (((P ×ˢ P).filter (fun p => bad s t p.1 p.2)).card:ℝ) ≤ 192 * L * U := by
  have hn := (Nat.mul_pos (pos_box hs) (pos_box ht)).ne'
  have hx : 1 ≤ X := by linarith [h.xp]
  have hv : ((s*t).divisors.card : ℝ) ≤ L := by
    apply hL.divisors
    rw [Nat.cast_mul]
    exact (mul_le_mul ((le_box h.qp.le hs).trans h.qx) ((le_box h.qp.le ht).trans h.qx)
      (by positivity) (zero_le_one.trans hx)).trans <|
        by rw [← sq]; exact pow_le_pow_right₀ hx (by decide)
  refine le_trans (count_or (fun p : Pair => p.1 = p.2)
    (count_inj Prod.fst ?_ ?_ h.card)
    (count_or (fun p => p.1 ∣ s*t) (count_pair ?_ hv h.card) (count_pair ?_ h.card hv))) ?_
  · exact fun _ hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · intro i hi j hj he
    exact Prod.ext he ((mem_filter.mp hi).2.symm.trans (he.trans (mem_filter.mp hj).2))
  · intro p hp
    obtain ⟨hh,hp⟩ := mem_filter.mp hp
    exact ⟨Nat.mem_divisors.mpr ⟨hp,hn⟩,
      (mem_product.mp (mem_filter.mp (mem_filter.mp hh).1).1).2⟩
  · intro p hp
    obtain ⟨hh,hnd⟩ := mem_filter.mp hp
    obtain ⟨hh',hne⟩ := mem_filter.mp hh
    obtain ⟨hh'',hbad⟩ := mem_filter.mp hh'
    obtain ⟨hu,hv⟩ := mem_product.mp hh''
    exact ⟨hu,Nat.mem_divisors.mpr ⟨excluded h hu hv hbad hne hnd,hn⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_right hL.one h.up.le]

theorem off_corr (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hs : s ∈ box Q) (ht : t ∈ box Q) (hu : u ∈ P) (hv : v ∈ P) (hne : s*u ≠ t*v) :
    ‖corr d N H s u t v‖ ≤ L*(2*H)^2 := by
  let j : ℤ := ((t*v:ℕ):ℤ) - (s*u:ℕ)
  have hj : j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne)
  have hsub : (box N).filter (meetAt s u t v) ⊆ j.natAbs.divisors := by
    intro n hn
    exact Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (mem_filter.mp hn).2.2.2),by omega⟩
  refine corr_bound h hs ht ((Nat.cast_le.mpr <| card_le_card hsub).trans (hL.tau_low ?_))
  unfold j
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (by positivity)).trans (product_size h ht hv),
    (sub_le_self _ (by positivity)).trans (product_size h hs hu)⟩

theorem err_pair (h : Stage d P X Q N H U R) (hL : Scale (X^8) L) (lam : ℕ → ℂ)
    (hs : s ∈ box Q) (ht : t ∈ box Q) :
    ‖∑ p ∈ P ×ˢ P with bad s t p.1 p.2, weighted d N H lam s p.1 t p.2‖ ≤
    768 * L^2 * U * H^2 * (‖lam s‖*‖lam t‖) := by
  have hl := hL.pos
  refine (norm_sum_le ..).trans ((sum_pos_bound (X := ‖lam s‖*‖lam t‖*(L*(2*H)^2)) ?_).trans
    ((mul_le_mul_of_nonneg_right (bad_card h hL hs ht) (by positivity)).trans
      (by apply le_of_eq; ring)))
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  rw [weighted,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (off_corr h hL hs ht (mem_product.mp hp).1
    (mem_product.mp hp).2 hb.1) (by positivity)

theorem errors (h : Stage d P X Q N H U R) (hL : Scale (X^8) L)
    (hw : ∑ s ∈ box Q, ‖lam s‖^2 ≤ Q) :
    ‖err P Q N H d lam‖ ≤ L^3*Q^2*U*H^2 := by
  have hu := h.up; have hq := h.qp; have hl := hL.pos
  refine (norm_sum_le ..).trans <| le_trans (sum_le_sum fun s hs =>
    (norm_sum_le ..).trans (sum_le_sum fun t ht => err_pair h hL lam hs ht)) ?_
  simp only [← mul_sum _ _ (768 * L^2 * U * H^2),← sum_mul_sum,← sq]
  have hc : (∑ s ∈ box Q, ‖lam s‖)^2 ≤ 2*Q*Q :=
    sum_sq_bound.trans (mul_le_mul (card_box hq.le) hw (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  calc
    _ = L^2 * 1536 * Q^2 * U * H^2 := by ring
    _ ≤ L^2 * L * Q^2 * U * H^2 := by
      have := (by norm_num : (1536:ℝ) ≤ 2^20).trans hL.large
      gcongr
    _ = _ := by ring

