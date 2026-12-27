import FQHEResearch.ChargedB01PowerRowCoordinates
import FQHEResearch.ChargedPairReductionCoefficient
import FQHEResearch.ChargedB02QPLowerPairWeightedRecurrence

namespace FQHEResearch
open Polynomial

noncomputable def chargedPowerRowA (κ c : ℂ) (F G : ℂ[X]) : ℂ[X] :=
  C κ*F-C c*(G-X*F).derivative

noncomputable def chargedPowerBasisA {a : ℕ} (κ c : ℂ) (r : Fin 2 × Fin a) : ℂ[X] :=
  chargedPowerRowA κ c (chargedBasisF r) (chargedBasisG r)

noncomputable def chargedPowerBasisB {a : ℕ} (r : Fin 2 × Fin a) : ℂ[X] :=
  chargedPhysicalRowB (chargedBasisF r) (chargedBasisG r)

theorem chargedPowerBasis_Aplus_cBprime {a : ℕ} (κ c w : ℂ) (r : Fin 2 × Fin a) :
    (chargedPowerBasisA κ c r).eval w+c*(chargedPowerBasisB r).derivative.eval w =
      κ*chargedEvalCovector 0 w r := by
  unfold chargedPowerBasisA chargedPowerRowA chargedPowerBasisB chargedPhysicalRowB
  rw [←chargedBasisF_eval]
  simp only [eval_sub,eval_mul,eval_C]
  ring

theorem chargedPowerBasis_Beval {a : ℕ} (w : ℂ) (r : Fin 2 × Fin a) :
    (chargedPowerBasisB r).eval w =
      chargedEvalCovector 1 w r-w*chargedEvalCovector 0 w r := by
  unfold chargedPowerBasisB chargedPhysicalRowB
  simp only [eval_sub,eval_mul,eval_X,chargedBasisF_eval,chargedBasisG_eval]

/-- Exact scalar in the arbitrary-power pair extraction. c=(p−1)/2
is essential; using the old c=1/2 would change the result for p≠2. -/
theorem chargedPowerBasis_pair_scalar {a : ℕ} (p : ℕ) (κ w : ℂ)
    (r t : Fin 2 × Fin a) :
    2*(p:ℂ)*((chargedPowerBasisA κ (chargedPowerC p) r).eval w*(chargedPowerBasisB t).eval w-
      (chargedPowerBasisA κ (chargedPowerC p) t).eval w*(chargedPowerBasisB r).eval w)+
    (p:ℂ)*((p:ℂ)-1)*((chargedPowerBasisB r).derivative.eval w*(chargedPowerBasisB t).eval w-
      (chargedPowerBasisB t).derivative.eval w*(chargedPowerBasisB r).eval w)=
    2*(p:ℂ)*κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
      chargedEvalCovector 0 w t*chargedEvalCovector 1 w r) := by
  calc
    _ = 2*(p:ℂ)*(
      ((chargedPowerBasisA κ (chargedPowerC p) r).eval w+
        chargedPowerC p*(chargedPowerBasisB r).derivative.eval w)*(chargedPowerBasisB t).eval w-
      ((chargedPowerBasisA κ (chargedPowerC p) t).eval w+
        chargedPowerC p*(chargedPowerBasisB t).derivative.eval w)*(chargedPowerBasisB r).eval w) := by
      unfold chargedPowerC
      ring
    _ = _ := by
      rw [chargedPowerBasis_Aplus_cBprime,chargedPowerBasis_Aplus_cBprime]
      simp_rw [chargedPowerBasis_Beval]
      ring

noncomputable def chargedPowerProjection {a q : ℕ} (κ c : ℂ)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (H : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  chargedQPProjectOnList (chargedPowerBasisA κ c) chargedPowerBasisB (fun _=>0) T
    (List.finRange (q+1)) H

end FQHEResearch
