import FQHEResearch.StaticD05ChartNorm

/-! Zeroth and first holomorphic coefficients of the pair displacement.
The first derivative uses the relative coordinate ξ=(zⱼ−zᵢ)/2. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable (e : Fin 6) (u : Sample 4)

def shiftPair := atPair (ends e).1 (ends e).2 (gaussian (ends e).1 u)

theorem shift_X (k : Fin 4) :
    shiftPair e u (X k) = point (ends e).1 (ends e).2 (gaussian (ends e).1 u) k :=
  eval₂Hom_X' _ _ _

theorem shift_C (c : ℂ) :
    shiftPair e u (C c) = Polynomial.C (Polynomial.C c) := eval₂Hom_C _ _ _

theorem shift_zero_X (k : Fin 4) :
    (shiftPair e u (X k)).coeff 0 = Polynomial.C (atSample u (chart e (X k))) := by
  rw [shift_X,chart_sample,point]
  split_ifs <;> simp_all [StaticD01.Plane.c]

theorem shift_one_X (k : Fin 4) :
    (shiftPair e u (X k)).coeff 1 = Polynomial.C (atSample u (chart e (diff e (X k)))) := by
  rw [shift_X,point,diff_apply]
  have hn := distinct e
  split_ifs <;> simp_all [StaticD01.Plane.c,pderiv_X,Pi.single_apply]

theorem shift_zero (f : P 4) :
    (shiftPair e u f).coeff 0 = Polynomial.C (atSample u (chart e f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift_C,chart,atSample]
  | add _ _ a b => simp only [map_add,Polynomial.coeff_add,a,b]
  | mul_X f k h => rw [map_mul,Polynomial.mul_coeff_zero,h,shift_zero_X,map_mul,map_mul,map_mul]

theorem shift_one (f : P 4) :
    (shiftPair e u f).coeff 1 = Polynomial.C (atSample u (chart e (diff e f))) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shift_C,diff_apply]
  | add _ _ a b => simp only [map_add,Polynomial.coeff_add,a,b]
  | mul_X f k h =>
    have hd : diff e (f*X k) = f * diff e (X k) + diff e f * X k := by
      simp only [diff_apply,pderiv_mul]
      ring
    rw [map_mul,Polynomial.mul_coeff_one,shift_zero,shift_one_X,h,shift_zero_X,hd]
    simp only [map_add,map_mul]

def derive (p : ℕ) (e : Fin 6) : P 4 →ₗ[ℂ] P 4 :=
  if p = 1 then LinearMap.id else diff e

theorem shift_jet {p : ℕ} (hp : p = 1 ∨ p = 2) (f : P 4) :
    (shiftPair e u f).coeff (p-1) = Polynomial.C (atSample u (chart e (derive p e f))) := by
  rcases hp with rfl | rfl
  · exact shift_zero e u f
  exact shift_one e u f

theorem derive_common (p : ℕ) (f : P 4) :
    derive p e (common e f) = common e (derive p e f) := by
  unfold derive
  split_ifs
  · rfl
  simp only [diff_apply,common_apply,map_sub,map_add,partial_comm (ends e).1 (ends e).2 f]
  ring

end
end FQHEResearch.StaticD05.Four
