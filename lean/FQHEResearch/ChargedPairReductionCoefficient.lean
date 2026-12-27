import FQHEResearch.ChargedTensorSliceDivision
import FQHEResearch.ChargedPairSpecialization
import FQHEResearch.ChargedSymbolicPairExtraction
import FQHEResearch.ChargedRowProductAction
import FQHEResearch.ChargedPair
import FQHEResearch.ChargedOutsideExtraction

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedBasisF_eval {a : ℕ} (r : Fin 2 × Fin a) (w : ℂ) :
    (chargedBasisF r).eval w=chargedEvalCovector (0 : Fin 2) w r := by
  classical
  by_cases h : r.1=0 <;> simp [chargedBasisF,chargedEvalCovector,h]

theorem chargedBasisG_eval {a : ℕ} (r : Fin 2 × Fin a) (w : ℂ) :
    (chargedBasisG r).eval w=chargedEvalCovector (1 : Fin 2) w r := by
  classical
  have h : r.1=0 ∨ r.1=1 := by omega
  rcases h with h|h <;> simp [chargedBasisG,chargedEvalCovector,h]

theorem chargedPhysicalRow_eval_AplusBprime (κ w : ℂ) (F G : ℂ[X]) :
    κ*F.eval w=(chargedPhysicalRowA κ F G).eval w+
      (chargedPhysicalRowB F G).derivative.eval w/2 := by
  simp only [chargedPhysicalRowA,chargedPhysicalRowB,eval_sub,eval_mul,eval_C]
  ring

theorem chargedPhysicalRow_eval_G (w : ℂ) (F G : ℂ[X]) :
    G.eval w=(chargedPhysicalRowB F G).eval w+w*F.eval w := by
  simp [chargedPhysicalRowB]
  <;> ring

theorem chargedPairBasis_scalar {a : ℕ} (κ w : ℂ) (r t : Fin 2 × Fin a) :
    (4*((chargedPhysicalRowA κ (chargedBasisF r) (chargedBasisG r)).eval w *
          (chargedPhysicalRowB (chargedBasisF t) (chargedBasisG t)).eval w -
        (chargedPhysicalRowA κ (chargedBasisF t) (chargedBasisG t)).eval w *
          (chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)).eval w) +
      2*((chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)).derivative.eval w *
          (chargedPhysicalRowB (chargedBasisF t) (chargedBasisG t)).eval w -
        (chargedPhysicalRowB (chargedBasisF t) (chargedBasisG t)).derivative.eval w *
          (chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)).eval w)) =
      4*κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
        chargedEvalCovector 0 w t*chargedEvalCovector 1 w r) := by
  let A₁ := chargedPhysicalRowA κ (chargedBasisF r) (chargedBasisG r)
  let B₁ := chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)
  let A₂ := chargedPhysicalRowA κ (chargedBasisF t) (chargedBasisG t)
  let B₂ := chargedPhysicalRowB (chargedBasisF t) (chargedBasisG t)
  change _ = 4*κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
    chargedEvalCovector 0 w t*chargedEvalCovector 1 w r)
  calc
    _ = 4*((A₁.eval w+B₁.derivative.eval w/2)*B₂.eval w -
        (A₂.eval w+B₂.derivative.eval w/2)*B₁.eval w) := by ring
    _ = 4*κ*((chargedBasisF r).eval w*(chargedBasisG t).eval w-
        (chargedBasisF t).eval w*(chargedBasisG r).eval w) :=
      chargedPair_fg κ w (A₁.eval w) (B₁.eval w) (B₁.derivative.eval w)
        (A₂.eval w) (B₂.eval w) (B₂.derivative.eval w)
        ((chargedBasisF r).eval w) ((chargedBasisF t).eval w)
        ((chargedBasisG r).eval w) ((chargedBasisG t).eval w)
        (chargedPhysicalRow_eval_AplusBprime κ w _ _)
        (chargedPhysicalRow_eval_AplusBprime κ w _ _)
        (chargedPhysicalRow_eval_G w _ _) (chargedPhysicalRow_eval_G w _ _)
    _ = _ := by rw [chargedBasisF_eval,chargedBasisF_eval,chargedBasisG_eval,chargedBasisG_eval]

theorem chargedPairSpecialize_lift_zero (q : ℕ) (w : ℂ) (p : ℂ[X]) :
    chargedPairSpecialize q w (chargedLiftRow (0 : Fin (q+2)) p)=
      MvPolynomial.C (p.eval w) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,Polynomial.eval_add,map_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial,
      map_mul,map_pow,chargedPairSpecialize_C,chargedPairSpecialize_X_zero]

/-- Original physical local antisymmetric pair action on actual Δ². -/
theorem chargedPairBasis_reduction {a q : ℕ} (κ w : ℂ) (r t : Fin 2 × Fin a) :
    chargedPairSpecialize q w
      (chargedPairExtract (0 : Fin (q+2)) 1
        (chargedBasisRowAt κ 0 r (chargedBasisRowAt κ 1 t
          ((chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^2)) -
         chargedBasisRowAt κ 0 t (chargedBasisRowAt κ 1 r
          ((chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^2)))) =
      MvPolynomial.C (4*κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
        chargedEvalCovector 0 w t*chargedEvalCovector 1 w r))*
      ((∏ i : Fin q, ((MvPolynomial.X i : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)^4)*
        (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2) := by
  rw [chargedVandermonde_sq_two_heads]
  simp only [chargedPairExtract,chargedBasisRowAt]
  rw [chargedRowAt_pair_coincidence 0 1 (by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega)]
  simp only [map_add,map_sub,map_mul,map_ofNat,chargedPairSpecialize_lift_zero,
    chargedPairSpecialize_collapse,chargedPairSpecialize_spectator]
  have hc := congrArg (fun z : ℂ => MvPolynomial.C z *
    ((∏ i : Fin q, ((MvPolynomial.X i : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)^4)*
      (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2)) (chargedPairBasis_scalar κ w r t)
  simpa only [map_add,map_sub,map_mul,map_ofNat] using hc

end FQHEResearch
