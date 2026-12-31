import FQHEResearch.ChargedF05Eval
import FQHEResearch.ChargedF05Jacobi

/-! The product rule for the Jacobi weight, on each open fiber. -/

open Function Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows

variable {n p : ℕ}

def density (p : ℕ) (x : Fin (n+1) → ℝ) := ∏ i, (rho p (x i) : ℂ)

theorem continuous_density (hp : 2 ≤ p) :
    Continuous (density (n:=n) p) :=
  continuous_finset_prod _ (fun _ _ =>
    Complex.continuous_ofReal.comp ((continuous_rho hp).comp (continuous_apply _)))

theorem density_update (p : ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (t : ℝ) :
    density p (update x i t) =
      (∏ j ∈ univ.erase i, (rho p (x j) : ℂ)) * (rho p t : ℂ) := by
  rw [density,← prod_erase_mul _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])

theorem weighted_Q (p : ℕ) (t : ℝ) (ha : 0 < t) (hb : t < 1) :
    HasDerivAt (fun s : ℝ => (rho p s : ℂ) * ((s : ℂ) * (s-1))^2)
      ((rho p t : ℂ) * beta p * ((t : ℂ)*(t-1)) * (2*t-1)) t := by
  have hn := (mul_pos ha (sub_pos.mpr hb)).ne'
  have dh := ((hasDerivAt_id' t).mul
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).rpow_const
      (p:=exponent p - 2) (Or.inl hn)
  have d :=  ((hasDerivAt_id' t).ofReal_comp.mul
    ((hasDerivAt_id' t).ofReal_comp.sub (hasDerivAt_const t (1 : ℂ))))
  have dq := d.mul d
  simp only [pow_two]
  convert dh.ofReal_comp.mul dq using 1
  simp only [rho,Real.rpow_sub_one hn]
  push_cast
  rw [exponent_coe]
  have h₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h₁ : (1 : ℂ) - t ≠ 0 := by exact_mod_cast (sub_pos.mpr hb).ne'
  field_simp
  ring

def primitive (p : ℕ) (i : Fin (n+1)) (H : P n) (x : Fin (n+1) → ℝ) :=
  density p x * value x (Q i)^2 * value x H

theorem primitive_deriv (p : ℕ) (i : Fin (n+1)) (H : P n)
    (x : Fin (n+1) → ℝ) (t : ℝ) (ha : 0 < t) (hb : t < 1) :
    HasDerivAt (fun s => primitive p i H (update x i s))
      (density p (update x i t) * value (update x i t) (jacobi p i H)) t := by
  have h := ((weighted_Q p t ha hb).const_mul
    (∏ j ∈ univ.erase i, (rho p (x j) : ℂ))).mul (value_partial x i t H)
  simp only [primitive,density_update,Q_value,update_self,mul_assoc] at *
  convert h using 1
  have hq := Q_value (update x i t) i
  have hd := Q_partial (update x i t) i
  simp only [jacobi,value,map_add,map_mul,MvPolynomial.eval_C,update_self] at hq hd ⊢
  rw [hq,hd]
  ring

end FQHEResearch.OrbitalWindow
