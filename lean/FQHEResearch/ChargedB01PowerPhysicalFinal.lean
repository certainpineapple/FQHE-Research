import FQHEResearch.ChargedB01PowerPhysicalBasis
import FQHEResearch.ChargedB01PowerIntegralEq4

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Polynomial of all genuinely integrated orthogonal LLL coefficients
of the actual Jastrow^p times exterior CF input. -/
noncomputable def chargedPowerActualProjection (p m q : ℕ)
    (v : chargedLiteralExterior m (q+1)) : MvPolynomial (Fin (q+1)) ℂ :=
  ∑ j : Fin (q+1)→Fin (p*q+m+1),MvPolynomial.monomial
    (chargedExponentVector (fun i=>(j i).val))
      (chargedB01PowerIntegralCoeff p m (chargedPowerPhysicalBasisF p m q) (chargedPowerPhysicalBasisG p m q)
        (chargedLiteralExteriorTensorEquiv m (q+1) v).val j)

theorem chargedPowerActualProjection_scaled (p m q : ℕ) (v : chargedLiteralExterior m (q+1)) :
    MvPolynomial.C ((((p*q+m:ℕ):ℂ)+2)^(q+1))*chargedPowerActualProjection p m q v =
      chargedPowerLiteralProjection p m q v := by
  classical
  unfold chargedPowerActualProjection
  rw [chargedB01PowerIntegralEq4 p m _ _ (chargedPowerPhysicalBasis_bounds p m q)]
  have hA : (fun r=>chargedB01SpinorA ((p*q:ℕ):ℂ) (m:ℂ)
      (chargedPowerPhysicalBasisF p m q r) (chargedPowerPhysicalBasisG p m q r)) =
      chargedPowerBasisA (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) := by
    funext r
    exact (chargedPowerPhysicalBasis_AB p m q r).1
  have hB : (fun r=>chargedB01SpinorB (chargedPowerPhysicalBasisF p m q r)
      (chargedPowerPhysicalBasisG p m q r)) = chargedPowerBasisB := by
    funext r
    exact (chargedPowerPhysicalBasis_AB p m q r).2
  rw [hA,hB]
  rfl

/-- Revised B01 B.4 on ACTUAL orthogonal sphere projection.
All p≥1; all m≥0; all N=q+1≥m+4. No parity restriction. -/
theorem chargedPowerActualProjection_injective (p m q : ℕ) (hp : 1≤p) (hm : m+4≤q+1) :
    Function.Injective (chargedPowerActualProjection p m q) := by
  intro v w he
  apply chargedPowerLiteralProjection_injective p m q hp hm
  rw [←chargedPowerActualProjection_scaled,←chargedPowerActualProjection_scaled,he]

/-- The actual integral coefficient map is a linear map with the
same global nonzero normalization. This explicitly transports the
B.4 dimension count, not just abstract injectivity of a function. -/
noncomputable def chargedPowerActualLinear (p m q : ℕ) :
    chargedLiteralExterior m (q+1)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ :=
  ((((p*q+m:ℕ):ℂ)+2)^(q+1))⁻¹ • chargedPowerLiteralProjection p m q

theorem chargedPowerActualLinear_eq (p m q : ℕ) (v : chargedLiteralExterior m (q+1)) :
    chargedPowerActualLinear p m q v=chargedPowerActualProjection p m q v := by
  let z : ℂ := (((p*q+m:ℕ):ℂ)+2)^(q+1)
  have hn : z≠0 := by
    unfold z
    apply pow_ne_zero
    exact_mod_cast (show p*q+m+2≠0 by omega)
  unfold chargedPowerActualLinear
  rw [LinearMap.smul_apply]
  change z⁻¹ • chargedPowerLiteralProjection p m q v=_
  rw [←chargedPowerActualProjection_scaled]
  change z⁻¹ • (MvPolynomial.C z*chargedPowerActualProjection p m q v)=_
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,←mul_assoc,←map_mul,
    inv_mul_cancel₀ hn,map_one,one_mul]

theorem chargedPowerActualLinear_finrank (p m q : ℕ) (hp : 1≤p) (hm : m+4≤q+1) :
    Module.finrank ℂ (LinearMap.range (chargedPowerActualLinear p m q))=
      Nat.choose (2*m+4) (q+1) := by
  have hI : Function.Injective (chargedPowerActualLinear p m q) := by
    intro v w h
    apply chargedPowerActualProjection_injective p m q hp hm
    simpa only [chargedPowerActualLinear_eq] using h
  rw [←(LinearEquiv.ofInjective _ hI).finrank_eq,chargedLiteralExterior_finrank]
  congr 1 <;> omega

end FQHEResearch
