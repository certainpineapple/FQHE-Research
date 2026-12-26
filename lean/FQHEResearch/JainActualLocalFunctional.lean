import FQHEResearch.JainCalibrationBasis
import FQHEResearch.JainPhysicalCalibration
import FQHEResearch.JainSixDirectionPolynomials
import FQHEResearch.JainSixEndpointNative
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

namespace FQHEResearch.JainActualLocalFunctional
open MvPolynomial
open FQHEResearch.JainCalibrationBasis
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixEndpointNative

abbrev LocalPoly := MvPolynomial (Fin 6) ℝ

/-- Eq16 on the actual shifted local polynomial. The common
particle monomial adds exactly one to each ordinary exponent. -/
noncomputable def shifted16 (p : ℕ) (a b : Bool) : Fin 6→₀ℕ :=
  exp6 (fun i=>eq16Six p a b (endpointColFrame i)+1)

noncomputable def coeffL (d : Fin 6→₀ℕ) : LocalPoly →ₗ[ℝ] ℝ where
  toFun := MvPolynomial.coeff d
  map_add' := by intro f g; exact MvPolynomial.coeff_add _ _ _
  map_smul' := by intro c f; simp [MvPolynomial.coeff_smul]

noncomputable def A (p : ℕ) : LocalPoly→ₗ[ℝ]ℝ := coeffL (shifted16 p false false)
noncomputable def B (p : ℕ) : LocalPoly→ₗ[ℝ]ℝ :=
  coeffL (shifted16 p false true)+((p:ℝ)+1)•A p
noncomputable def E (p : ℕ) : LocalPoly→ₗ[ℝ]ℝ :=
  coeffL (shifted16 p true false)+((p:ℝ)+1)•A p
noncomputable def C (p : ℕ) : LocalPoly→ₗ[ℝ]ℝ :=
  coeffL (shifted16 p true true)+((p:ℝ)+1)•coeffL (shifted16 p false true)-
    (4*((p:ℝ)+1))•A p

/-- The exact reduced Eq20/21 functional after E=-4A. -/
noncomputable def L (p : ℕ) (x : ℝ) : LocalPoly→ₗ[ℝ]ℝ :=
  (16*(x-1))•A p+(12*x-8)•B p+x^2•C p

/-- The literal A/B calibration determinant is nonzero from
the actual Eq19 column values, allowing arbitrary nonzero
physical normalization scales kU,kV. -/
theorem calibrated_measurements_independent (p : ℕ) (x kU kV : ℝ)
    (hx : x≠0) (hU : kU≠0) (hV : kV≠0)
    (u v : LocalPoly)
    (huA : A p u=0) (huB : B p u=kU*x^2)
    (hvA : A p v=kV*x^2) :
    A p u*B p v-A p v*B p u≠0 := by
  rw [huA,huB,hvA,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hV (pow_ne_zero _ hx))
    (mul_ne_zero hU (pow_ne_zero _ hx)))

/-- Exact completion of the original E=-4A and normal-direction
argument once true physical rank and calibration membership
hold. This lemma uses both actual calibrations as a basis;
no A/B/C independence of hypothetical functions is assumed. -/
theorem calibration_closes_functionals (p : ℕ) (x kU kV : ℝ)
    (hx : x≠0) (hU : kU≠0) (hV : kV≠0)
    (U V u v F : LocalPoly) (a b c d r s : ℝ)
    (hu : u=a•U+b•V) (hv : v=c•U+d•V) (hF : F=r•U+s•V)
    (huA : A p u=0) (huB : B p u=kU*x^2) (huC : C p u=kU*(8-12*x))
    (hvA : A p v=kV*x^2) (hvB : B p v=kV*(-4*x^2)) (hvC : C p v=kV*(32*x-16))
    (huE : E p u= -4*A p u) (hvE : E p v= -4*A p v) :
    E p F= -4*A p F ∧ L p x F=0 := by
  have hdet := calibrated_measurements_independent p x kU kV hx hU hV u v huA huB hvA
  have huL : L p x u=0 := by
    simp only [L,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,huA,huB,huC]
    ring
  have hvL : L p x v=0 := by
    simp only [L,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hvA,hvB,hvC]
    ring
  have hUe : (E p+(4:ℝ)•A p) u=0 := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,huE]
    ring
  have hVe : (E p+(4:ℝ)•A p) v=0 := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hvE]
    ring
  have hE := actual_calibrations_annihilate U V u v F a b c d r s hu hv hF
    (A p) (B p) (E p+(4:ℝ)•A p) hdet hUe hVe
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hE
  constructor
  · linarith
  · exact actual_calibrations_annihilate U V u v F a b c d r s hu hv hF
      (A p) (B p) (L p x) hdet huL hvL

end FQHEResearch.JainActualLocalFunctional
