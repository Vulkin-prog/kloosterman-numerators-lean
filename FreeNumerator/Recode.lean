module

public import FreeNumerator.Transfer

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace FreeNumerator
@[expose] public section

open List4 ZMod
namespace Off
variable {P : Finset ℕ} {X Q N H U R L : ℝ} {d : Block}
  {x y a b u v n : ℕ} {r : ℤ} {t : Tr}


abbrev Cell := ℕ × ℕ × ℕ

def keep (d : Block) (x y a b u : ℕ) (i : Cell) :=
  Safe x y a b u i.1 ∧ meetAt (x*a) u (y*b) i.1 i.2.1 ∧ d.γ (x*a) i.2.2 ≠ 0

def cells (P : Finset ℕ) (N H : ℝ) (d : Block) (x y a b u : ℕ) :=
  (P ×ˢ box N ×ˢ freqs H).filter (keep d x y a b u)

def pack (x y a b u : ℕ) (i : Cell) : Tr :=
  ⟨i.1,ratio x y a b u i.1 i.2.1,i.2.2⟩

def unpack (f : Row a) (b : ℕ) (t : Tr) : Cell := (t.v,f.n b t,t.h)

theorem mem_cells {i : Cell} :
    i ∈ cells P N H d x y a b u ↔ (i.1 ∈ P ∧ i.2.1 ∈ box N ∧ i.2.2 ∈ freqs H) ∧
      keep d x y a b u i := by
  simp only [cells,mem_filter,mem_product]

theorem pack_data (h : Stage d P X Q N H U R) (hx : 0 < x)
    (ha : x*a ∈ box Q) (hb : y*b ∈ box Q) (hu : u ∈ P)
    (z : ZMod y) {i : Cell} (hi : i ∈ cells P N H d x y a b u) :
    let f := rows d N x y u z a
    let l := pack x y a b u i
    l ∈ triples P H (R / g x y) ∧ f.ok b l ∧ f.n b l = i.2.1 := by
  obtain ⟨⟨hv,hn,hj⟩,hs,hm,hγ⟩ := mem_cells.mp hi
  obtain ⟨hw,he⟩ := get_eq hm
  have hr := hs.nz (h.amp.prime u hu) he
  have hp := (hs.difference hx he).1
  have ht := ratio_bound h hx ha hb hu hv hn he
  have hh := h.rp
  have he' : (left x y a u : ℤ)-((e₂ x y*i.1:ℕ):ℤ)*b =
      ratio x y a b u i.1 i.2.1 * i.2.1 := by
    rw [← Nat.cast_mul]; exact he
  exact ⟨triple_mem.mpr ⟨hv,mem_filter.mpr ⟨(band_iff (by positivity)).mpr ht,hr⟩,hj⟩,
    ⟨⟨hγ,hs.loose,hp⟩,hs.ba,hs.bw,hs.bu,hs.bv,Lin.make hr he' hn hw⟩,
    Lin.unique hr he'⟩

theorem unpack_data (hx : 0 < x) (hf : Fixed x y a u) {z : ZMod y}
    (ht : t ∈ triples P H R) (ho : (rows d N x y u z a).ok b t) :
    let i := unpack (rows d N x y u z a) b t
    i ∈ cells P N H d x y a b u ∧ pack x y a b u i = t := by
  let l := (rows d N x y u z a).n b t
  obtain ⟨had,ha,hw,hu,hv,hn⟩ := ho
  have hs : Safe x y a b u t.v := ⟨hf,had.2.1,ha,hw,hu,hv⟩
  have he : (left x y a u:ℤ)-right x y b t.v = t.r*l := by
    rw [right,Nat.cast_mul]
    exact hn.eq
  obtain ⟨ht,_,hh⟩ := triple_mem.mp ht
  have hn' : l ∈ box N := hn.range
  refine ⟨mem_cells.mpr ⟨⟨ht,hn',hh⟩,hs,hs.meet hx he hn.cop,had.1⟩,?_⟩
  exact tr_ext rfl (ratio_unique (pos_box hn') he) rfl

def channel (P : Finset ℕ) (N H : ℝ) (d : Block) (x y a b u j : ℕ) :=
  ∑ i ∈ cells P N H d x y a b u,
    d.wave (x*a) i.2.2 i.2.1 * conj (raw (y*b) (d.num (y*b) j) i.2.1)

theorem channel_poly (h : Stage d P X Q N H U R) (hx : 0 < x) (hy : 0 < y)
    (ha : a ∈ firsts Q x y u) (hb : b ∈ box (Q/y)) (hu : u ∈ P) (j : ℕ) :
    channel P N H d x y a b u j =
      poly (triples P H (R / g x y)) ((rows d N x y u (ζ d y b j) a).entry b)
        (Sample.alpha (unitD d x y u b) a (d.k (y*b)) j) := by
  let f := rows d N x y u (ζ d y b j) a
  obtain ⟨ha,hf⟩ := mem_filter.mp ha
  have h1 := (in_scaled h.qp.le hx).mp ha
  have h2 := (in_scaled h.qp.le hy).mp hb
  have hpack := fun i hi => pack_data h hx h1 h2 hu (ζ d y b j) (i := i) hi
  unfold channel poly
  rw [← sum_filter_of_ne (p := f.ok b) (by
    intro t ht hn; exact of_not_not fun h => hn (by rw [Row.entry_off h,zero_mul]))]
  refine sum_bij' (fun i _ => pack x y a b u i) (fun t _ => unpack f b t)
    (fun i hi => mem_filter.mpr ⟨(hpack i hi).1,(hpack i hi).2.1⟩)
    (fun t ht => (unpack_data hx hf (mem_filter.mp ht).1 (mem_filter.mp ht).2).1)
    ?_ (fun t ht => (unpack_data hx hf (mem_filter.mp ht).1 (mem_filter.mp ht).2).2) ?_
  · intro i hi
    exact Prod.ext rfl (Prod.ext (hpack i hi).2.2 rfl)
  · intro i hi
    obtain ⟨hs,hm,_⟩ := (mem_cells.mp hi).2
    exact transfer d N hx hy (pos_box ha) (pos_box hb) hs hm (get_eq hm).2
      (h.block.cop _ h2) j (hpack i hi).2.1 (hpack i hi).2.2

