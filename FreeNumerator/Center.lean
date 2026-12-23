module

public import FreeNumerator.Free
public import PrimeVariance.Ramanujan

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open ZMod Real PrimeVariance
variable {X L Q M N P D W Y K U H T : ℝ} {β : ℕ → ℂ}
  {q k d v c m n a b : ℕ} {I J : Finset ℕ} {ξ : ℝ}


def delta (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) - (if t.Coprime q then (q.totient:ℂ)⁻¹ else 0)

def average (d : ℕ) := (ArithmeticFunction.moebius d : ℂ) / d.totient

def ray (q k m : ℕ) := phase (m*((k:ℝ)/q))

theorem ray_ch (hq : 0 < q) (k m : ℕ) :
    ray q k m = ch q ((k:ZMod q)*m) := by
  rw [← Nat.cast_mul,← Int.cast_natCast,ch_int hq,e,Int.cast_natCast,Nat.cast_mul]
  unfold ray; congr 1; ring

theorem unit_ray (hq : 0 < q) (k : ℕ) :
    ∑ a ∈ units q, ray q k a = ramanujan q k := by
  rw [ramanujan_eq_phase hq,Int.cast_natCast]; rfl

theorem sum_ray [NeZero q] (k : ℕ) :
    ∑ x : (ZMod q)ˣ, ch q ((k:ZMod q) * x.val) = ramanujan q k := by
  rw [← unit_ray (NeZero.pos _) k,← sum_val_units]
  simp_rw [ray_ch (NeZero.pos q),natCast_zmod_val]

theorem reduce_ray (hq : 0 < q) (k : ℕ) (x : ZMod q) :
    ch q ((k:ZMod q)*x) =
      ch (denom q k) ((numer q k:ZMod (denom q k))*
        castHom (den_dvd q k) (ZMod (denom q k)) x) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨y,rfl⟩ := natCast_zmod_surjective (n := q) x
  rw [map_natCast,← ray_ch hq,← ray_ch (den_pos hq k),ray,ray,num_frac hq k]

theorem ramanujan_average (hq : 0 < q) (hk : k < q) :
    ramanujan q k = (q.totient:ℂ) * average (denom q k) := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (denom q k) := ⟨(den_pos hq k).ne'⟩
  have he := sum_units_map (den_dvd q k) fun a =>
    ch (denom q k) ((numer q k:ZMod (denom q k))*a.val)
  change (_:ℂ) * (∑ x : (ZMod q)ˣ, ch (denom q k) (_*
    castHom (den_dvd q k) (ZMod (denom q k)) x.val)) = _ at he
  simp_rw [← reduce_ray hq,sum_ray] at he
  rw [ramanujan_unit (den_pos hq k).ne' (n := ↑(numer q k))
    (by simpa using (unit_iff.mp (num_unit hk)).2.symm)] at he
  have hd : ((denom q k).totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (den_pos hq k)).ne'
  rw [average,← mul_div_assoc,eq_div_iff hd,mul_comm]
  exact he

theorem orth_range (hq : 0 < q) (x : ZMod q) :
    ∑ k ∈ range q, ch q ((k:ZMod q)*x) = if x = 0 then (q:ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← sum_val]
  simp_rw [natCast_zmod_val,ch_std]
  exact char_orthogonal x

theorem orth_ray (hq : 0 < q) (x : ZMod q) (m : ℕ) :
    ∑ k ∈ range q, conj (ray q k m)*ch q ((k:ZMod q)*x) =
       if x = (m:ZMod q) then (q:ℂ) else 0 := by
  simp_rw [ray_ch hq,mul_comm (conj _),← ch_sub,← mul_sub]
  simp only [orth_range hq,sub_eq_zero]

theorem orth_units (hq : 0 < q) (m : ℕ) :
    ∑ k ∈ range q, conj (ray q k m)*ramanujan q k =
      if m.Coprime q then (q:ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  simp_rw [← sum_ray (q := q),mul_sum]
  rw [sum_comm]
  simp_rw [orth_ray hq]
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm,sum_eq_single (unitOfCoprime m hm)]
    · exact ite_eq_left rfl
    · exact fun a _ ha => ite_eq_right (fun h => ha (Units.ext h))
    · simp
  rw [ite_eq_right hm]
  exact sum_eq_zero fun a _ => ite_eq_right fun h => hm <| (isUnit_iff_coprime ..).mp
    (by rw [← h]; exact a.isUnit)

theorem orth_mean (hq : 0 < q) (m : ℕ) :
    ∑ k ∈ range q, conj (ray q k m)*average (denom q k) =
      (q:ℂ)*(if m.Coprime q then (q.totient:ℂ)⁻¹ else 0) := by
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  apply mul_left_cancel₀ ht
  rw [mul_sum]
  have h (k : ℕ) (hk : k ∈ range q) :
      (q.totient:ℂ)*(conj (ray q k m)*average (denom q k)) = conj (ray q k m)*ramanujan q k := by
    rw [ramanujan_average hq (mem_range.mp hk)]; ring
  rw [sum_congr rfl h,orth_units hq]
  split <;> field_simp
  simp

def centered (q c k n : ℕ) :=
  recPhase q ((c:ZMod q)*k) n - if n.Coprime q then average (denom q k) else 0

theorem eq_inv (hn : n.Coprime q) (m c : ℕ) :
    (c:ZMod q)*(n:ZMod q)⁻¹ = m ↔ ((m*n:ℕ):ZMod q) = c := by
  rw [Nat.cast_mul]
  constructor
  · intro h
    rw [← h,mul_assoc,inv_mul_of_unit _ (unit_nat hn),mul_one]
  · intro h
    rw [← h,mul_assoc,mul_inv_of_unit _ (unit_nat hn),mul_one]

theorem recode (hq : 0 < q) (hc : c.Coprime q) (m n : ℕ) :
    (q:ℂ)*delta q c (m*n) = ∑ k ∈ range q, conj (ray q k m)*centered q c k n := by
  by_cases hn : n.Coprime q
  · have hh (k : ℕ) : (c:ZMod q)*k*(n:ZMod q)⁻¹ = k*((c:ZMod q)*(n:ZMod q)⁻¹) := by ring
    have hmc : (m*n).Coprime q ↔ m.Coprime q := Nat.coprime_mul_iff_left.trans ⟨And.left,fun h => ⟨h,hn⟩⟩
    simp only [centered,recPhase,ite_eq_left hn,hh,mul_sub,sum_sub_distrib,
      orth_ray hq,eq_inv hn,orth_mean hq,delta,hmc,mul_ite,
      mul_one,mul_zero]
  · have he : ¬((m*n:ℕ):ZMod q) = c := by
      intro h
      exact hn (Nat.coprime_mul_iff_left.mp ((cop_change ((natCast_eq_natCast_iff ..).mp h)).mpr hc)).2
    rw [delta,ite_eq_right he]; simp [centered,recPhase,hn,Nat.coprime_mul_iff_left]
