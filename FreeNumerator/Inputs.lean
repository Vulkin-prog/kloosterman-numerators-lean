module

public import FreeNumerator.Difference

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


def triples (P : Finset ℕ) (H R : ℝ) :=
  (P ×ˢ Sample.diffs R ×ˢ freqs H).image fun t => Tr.mk t.1 t.2.1 t.2.2

lemma triple_mem : t ∈ triples P H R ↔ t.v ∈ P ∧ t.r ∈ Sample.diffs R ∧ t.h ∈ freqs H := by
  constructor
  · intro ht
    obtain ⟨⟨v,r,j⟩,ht',rfl⟩ := mem_image.mp ht
    simpa only [mem_product] using ht'
  · rintro ⟨hv,hr,hh⟩
    exact mem_image.mpr ⟨(t.v,t.r,t.h),mem_product.mpr ⟨hv,mem_product.mpr ⟨hr,hh⟩⟩,rfl⟩

theorem window (h : Amplifier P H U) (hr : 1 ≤ R) : Window (triples P H R) U H R :=
  ⟨⟨h.hu.1,h.hu.2,hr⟩,
    fun _ ht => h.prime _ (triple_mem.mp ht).1,
    fun _ ht => h.large _ (triple_mem.mp ht).1,
    fun _ ht => h.small _ (triple_mem.mp ht).1,
    fun _ ht => (mem_freq (zero_le_one.trans h.hu.1)).mp (triple_mem.mp ht).2.2,
    fun _ ht => (band_iff (zero_le_one.trans hr)).mp
      (mem_filter.mp (triple_mem.mp ht).2.1).1,
    fun _ ht => (mem_filter.mp (triple_mem.mp ht).2.1).2⟩

def firsts (Q : ℝ) (x y u : ℕ) := (box (Q/x)).filter fun a => Fixed x y a u

def C (d : Block) (x y a : ℕ) : ZMod a :=
  -(d.c (x*a):ZMod a) * (x:ZMod a)⁻¹ * (e₂ x y:ZMod a)⁻¹

def D (d : Block) (x y u b : ℕ) : ZMod b :=
  -(d.c (y*b):ZMod b) * (y:ZMod b)⁻¹ * (e₁ x y:ZMod b)⁻¹ * (u:ZMod b)⁻¹

def unitD (d : Block) (x y u b : ℕ) :=
  if IsUnit (D d x y u b) then D d x y u b else 1

def ζ (d : Block) (y b j : ℕ) :=
  -(d.num (y*b) j : ZMod y) * (b:ZMod y)⁻¹

def coeff (d : Block) (x a : ℕ) (z : ZMod y) (t : Tr) (n : ℕ) :=
  d.γ (x*a) t.h * ch x ((d.num (x*a) t.h : ZMod x) * (a:ZMod x)⁻¹ * (n:ZMod x)⁻¹) *
    ch y (z*(n:ZMod y)⁻¹)

def admissible (d : Block) (x y a u : ℕ) (t : Tr) :=
  d.γ (x*a) t.h ≠ 0 ∧ Loose x y a u t.v ∧
  t.r.natAbs.Coprime (e₂ x y*t.v) ∧ t.r.natAbs.Coprime a

def rows (d : Block) (N : ℝ) (x y u : ℕ) (z : ZMod y) : Rows :=
  fun a => ⟨N,w x y,left x y a u,e₂ x y,u,d.k (x*a),C d x y a,admissible d x y a u,coeff d x a z⟩

theorem unitD_isUnit (d : Block) (x y u b : ℕ) : IsUnit (unitD d x y u b) := by
  unfold unitD; split <;> simp_all

theorem Fixed.unitC (h : Fixed x y a u) (hd : (d.c (x*a)).Coprime (x*a)) :
    IsUnit (C d x y a) :=
  (((unit_nat (Nat.coprime_mul_iff_right.mp hd).2).neg).mul
    (unit_inv (unit_nat (cop_w.mp h.aw).1.symm))).mul
    (unit_inv (unit_nat (Nat.Coprime.of_dvd_left (er x y) (cop_w.mp h.aw).2.symm)))

theorem Safe.unitD_eq (h : Safe x y a b u v) (hd : (d.c (y*b)).Coprime (y*b)) :
    unitD d x y u b = D d x y u b :=
  ite_eq_left <| ((((unit_nat (Nat.coprime_mul_iff_right.mp hd).2).neg).mul
    (unit_inv (unit_nat (cop_w.mp h.bw).2.symm))).mul
    (unit_inv (unit_nat (Nat.Coprime.of_dvd_left (el x y) (cop_w.mp h.bw).1.symm)))).mul
    (unit_inv (unit_nat h.bu.symm))

lemma ng_mono (ha : 0 < a) (hx : 0 < x) (j : ℤ) : ng a j ≤ ng (x*a) j :=
  Nat.le_of_dvd (ng_pos (Nat.mul_pos hx ha) _)
    (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (dvd_mul_left ..)) (Nat.gcd_dvd_right ..))

theorem row_valid (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (ha : a ∈ firsts Q x y u) (z : ZMod y) (Y : ℝ) :
    (rows d N x y u z a).Valid (triples P H Y) H := by
  obtain ⟨h₁,hf⟩ := mem_filter.mp ha
  have hs := (in_scaled h.qp.le hx).mp h₁
  refine ⟨wpos hx hy,h.prime hu,hf.aw.symm,hf.ua,hf.unitC (h.block.cop _ hs),
    ?_,?_,fun t ht => (mem_filter.mp (triple_mem.mp ht).2.1).2,
    fun t ht => h.amp.prime _ (triple_mem.mp ht).1,
    fun _ _ ht => ht.2.2.1,fun _ _ ht => ht.2.2.2,fun _ _ ht => ht.2.1.va,?_⟩
  · intro t ht hv i j hij
    change i ≡ j [MOD w x y] at hij
    show coeff d x a z t i = coeff d x a z t j
    rw [coeff,coeff,inv_change (hij.of_dvd (Nat.dvd_lcm_left ..)),
      inv_change (hij.of_dvd (Nat.dvd_lcm_right ..))]
  · intro t ht _ n _
    show ‖coeff d x a z t n‖ ≤ 1
    simp only [coeff,norm_mul,ch_norm,mul_one]
    exact h.block.bounded _ hs _ (triple_mem.mp ht).2.2
  · intro t ht hv
    exact (Nat.cast_le.mpr <| ng_mono (pos_box h₁) hx _).trans
      (h.block.support _ hs _ (triple_mem.mp ht).2.2 hv.1)


theorem batch (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (hu : u ∈ P) (hr : 1 ≤ R / g x y) (z : ZMod y) :
    Batch (triples P H (R / g x y)) (firsts Q x y u) (rows d N x y u z)
      X (Q/x) (Q/y) (w x y) U H (R / g x y) := by
  have hq := h.qp
  have hg := gpos (y := y) hx
  refine ⟨window h.amp hr,h.xp,by positivity,by positivity,by positivity,
    (mul_le_mul_of_nonneg_left (div_le_self hq.le (by exact_mod_cast hx))
      (by norm_num)).trans h.qx,
    h.ux,(div_le_self h.rp.le (by exact_mod_cast hg)).trans h.rx,filter_subset ..,
    fun _ ha => row_valid h hx hy hu ha z _,fun _ _ => le_rfl,
    fun _ _ => (h.amp.small _ hu).trans h.ux,fun _ _ => ⟨h.np.le,h.nx⟩⟩

