module

public import FreeNumerator.InflatedGauss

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


/-- Normalized additive transform of a Dirichlet character at level q. -/
def coef (χ : DC q) (k : ℕ) :=
  (∑ x ∈ units q, χ x * ray q k x)/(q.totient:ℂ)

theorem coef_units [NeZero q] (χ : DC q) (k : ℕ) :
    coef χ k = (∑ x : (ZMod q)ˣ, χ x.val * ch q ((k:ZMod q)*x.val))/(q.totient:ℂ) := by
  rw [coef,← sum_val_units]
  simp_rw [ray_ch (NeZero.pos _),natCast_zmod_val]

theorem coef_gauss [NeZero q] (χ : DC q) (k : ℕ) :
    coef χ k = gaussSum χ (stdAddChar.mulShift (k:ZMod q)) / (q.totient:ℂ) := by
  rw [coef_units,gauss_units]
  simp_rw [ch_std,AddChar.mulShift_apply]

theorem support [NeZero q] {χ : DC q} (hk : coef χ k ≠ 0) : χ.conductor ∣ denom q k := by
  let e := stdAddChar.mulShift (k:ZMod q)
  have he : e.mulShift (denom q k:ZMod q) = 1 := by
    have hu : (k:ZMod q)*(denom q k:ZMod q) = 0 := by
      rw [← Nat.cast_mul,natCast_eq_zero_iff]
      exact ⟨numer q k,by
        conv_lhs => lhs; rw [← lift_num (NeZero.pos q) k]
        rw [liftNum,mul_right_comm,Nat.div_mul_cancel (den_dvd ..)]⟩
    ext1 x
    simp only [e,AddChar.mulShift_apply,← mul_assoc,hu,zero_mul,AddChar.map_zero_eq_one,
      one_apply]
  apply χ.conductor_dvd_of_mem_conductorSet
  apply factorsThrough_of_gaussSum_ne_zero e (den_dvd ..) he
  rw [coef_gauss] at hk
  exact fun h => hk (by change gaussSum χ e / _ = _; rw [h,zero_div])

theorem coef_down [NeZero q] (hd : d ∣ q) [NeZero d] (ψ : DC d) (v : ℕ) :
    coef (changeLevel hd ψ) (liftNum q d v) = coef ψ v := by
  have he (x : ZMod q) : ch q ((liftNum q d v:ZMod q)*x) =
      ch d ((v:ZMod d)*castHom hd (ZMod d) x) := by
    obtain ⟨n,rfl⟩ := natCast_zmod_surjective (n := q) x
    rw [map_natCast,← ray_ch (NeZero.pos _),← ray_ch (NeZero.pos _)]
    let : NeZero (q/d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) (NeZero.pos d)).ne'⟩
    have hh : ((q/d:ℕ):ℝ)*d = q := by exact_mod_cast Nat.div_mul_cancel hd
    rw [ray,ray,liftNum,Nat.cast_mul]
    congr 2
    exact (div_eq_div_iff (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne d)).mpr (by rw [mul_right_comm,hh,mul_comm])
  rw [coef_units,coef_units,div_eq_div_iff
    (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')
    (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'),mul_comm,mul_comm _ (q.totient:ℂ)]
  simp_rw [changeLevel_eq_cast_of_dvd,he]
  exact sum_units_map hd (fun a => ψ a.val * ch d ((v:ZMod d)*a.val))

theorem coef_unit [NeZero d] (ψ : DC d) (u : (ZMod d)ˣ) :
    coef ψ u.val.val = (gaussSum ψ stdAddChar / (d.totient:ℂ))*ψ⁻¹ u.val := by
  rw [coef_gauss,natCast_zmod_val,gaussSum_mulShift_eq]; ring
