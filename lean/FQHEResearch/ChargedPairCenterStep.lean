import FQHEResearch.ChargedFullSymbolicRecurrence
import FQHEResearch.ChargedWFactorRows
import FQHEResearch.ChargedCenters

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPairSpecialize_lift_one (q : ℕ) (w : ℂ) (p : ℂ[X]) :
    chargedPairSpecialize q w (chargedLiftRow (1 : Fin (q+2)) p)=MvPolynomial.C (p.eval w) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow_add,map_add,eval_add,hp,hr]
  | monomial k c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial,
      map_mul,map_pow,chargedPairSpecialize_C,chargedPairSpecialize_X_one]

theorem chargedWCross_specialize {n : ℕ} (W : ℂ[X]) (w : ℂ) :
    chargedPairSpecialize (n+1) w
      (chargedWCross W : MvPolynomial (Fin (n+3)) ℂ) =
      MvPolynomial.C (W.eval w)^8*chargedWCross W := by
  classical
  unfold chargedWCross
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [map_mul,map_pow,map_prod,Fin.succ_zero_eq_one,chargedPairSpecialize_lift_zero,
    chargedPairSpecialize_lift_one,chargedPairSpecialize_lift_tail]
  ring

theorem chargedWCross_insert {n : ℕ} (S : Finset ℂ) (w : ℂ) (hw : w∉S) :
    (chargedWCross (chargedCenterProduct (insert w S)) : MvPolynomial (Fin (n+1)) ℂ) =
      chargedWCross (chargedCenterProduct S)*
      (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^4) := by
  classical
  rw [chargedCenterProduct_insert S w hw]
  simp only [chargedWCross,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_C]
  have hx (i : Fin (n+1)) : chargedLiftRow i (X : ℂ[X])=MvPolynomial.X i := by simp [chargedLiftRow]
  simp only [hx,mul_pow,Finset.prod_mul_distrib]
  ring

theorem chargedProjection_pair_center_step {a n : ℕ} (κ : ℂ)
    (S : Finset ℂ) (w : ℂ) (hw : w∉S)
    (T : (Fin (n+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPairReduction (n+1) w
      (chargedProjectionLinear κ T
        (chargedWCross (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin (n+3)) ℂ)^2))) =
      MvPolynomial.C (4*κ*((chargedCenterProduct S).eval w)^8)*
        chargedProjectionLinear κ
          (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
          (chargedWCross (chargedCenterProduct (insert w S))*
            ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2)) := by
  rw [chargedVandermonde_sq_two_heads]
  rw [show chargedWCross (chargedCenterProduct S)*
      ((chargedDifference (0 : Fin (n+3)) 1)^2*chargedPairSpectatorFactor (n+1)) =
      (chargedDifference (0 : Fin (n+3)) 1)^2*
        (chargedWCross (chargedCenterProduct S)*chargedPairSpectatorFactor (n+1)) by ring]
  rw [chargedProjection_pair_symbolic_recurrence κ w _ T hAlt]
  have hs := map_mul (chargedPairSpecialize (n+1) w) (chargedWCross (chargedCenterProduct S)) (chargedPairSpectatorFactor (n+1))
  rw [hs,chargedWCross_specialize,chargedPairSpecialize_spectator,chargedWCross_insert S w hw]
  have he : MvPolynomial.C ((chargedCenterProduct S).eval w)^8*
      chargedWCross (chargedCenterProduct S)*
        ((∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^4)*
          (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2) =
      (( (chargedCenterProduct S).eval w)^8 : ℂ) •
        (chargedWCross (chargedCenterProduct S)*
          (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^4)*
          (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2) := by
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
    rw [map_pow]
    ring
  rw [he,map_smul]
  change _=_
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul]
  ring

end FQHEResearch
