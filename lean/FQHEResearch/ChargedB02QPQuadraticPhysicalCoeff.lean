import FQHEResearch.ChargedB02QPQuadraticAllBasis
import FQHEResearch.ChargedB02QPFluxQuadraticDegree

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Three actual homogeneous quadratic-conjugate components; b is
the number of barred-v factors (0, 1, or 2). -/
noncomputable def chargedQPQuadraticOp (D : ℕ) (b : Fin 3) (H : ℂ[X]) : ℂ[X] :=
  if b.val=0 then chargedQPAffineUU ((D+2:ℕ):ℂ) H
  else if b.val=1 then chargedQPAffineUV ((D+2:ℕ):ℂ) H
  else chargedQPAffineVV H

theorem chargedQPQuadraticOp_add (D : ℕ) (b : Fin 3) (H K : ℂ[X]) :
    chargedQPQuadraticOp D b (H+K)=chargedQPQuadraticOp D b H+chargedQPQuadraticOp D b K := by
  unfold chargedQPQuadraticOp
  split_ifs <;> simp only [chargedQPAffineUU_expand,chargedQPAffineUV_expand,chargedQPAffineVV,
    derivative_add] <;> ring

theorem chargedQPQuadraticOp_Cmul (D : ℕ) (b : Fin 3) (c : ℂ) (H : ℂ[X]) :
    chargedQPQuadraticOp D b (C c*H)=C c*chargedQPQuadraticOp D b H := by
  unfold chargedQPQuadraticOp
  split_ifs <;> simp only [chargedQPAffineUU_expand,chargedQPAffineUV_expand,chargedQPAffineVV,
    derivative_C_mul] <;> ring

theorem chargedQPQuadraticOp_zero (D : ℕ) (b : Fin 3) :
    chargedQPQuadraticOp D b 0=0 := by
  unfold chargedQPQuadraticOp
  split_ifs <;> simp [chargedQPAffineUU_expand,chargedQPAffineUV_expand,chargedQPAffineVV]

theorem chargedQPQuadraticOp_sum {I : Type*} (D : ℕ) (b : Fin 3)
    (S : Finset I) (p : I→ℂ[X]) :
    chargedQPQuadraticOp D b (∑ i∈S,p i)=∑ i∈S,chargedQPQuadraticOp D b (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedQPQuadraticOp_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,chargedQPQuadraticOp_add,ih]

theorem chargedQPQuadraticOp_basis (D k : ℕ) (hk : k≤D+2) (b : Fin 3) (j : Fin (D+1)) :
    chargedQPQuadraticDen D*chargedQPQuadraticBasisCoeff D k b.val j=
      (chargedQPQuadraticOp D b (X^k)).coeff j.val := by
  fin_cases b
  · exact chargedQPQuadraticBasis_UU D k hk j
  · exact chargedQPQuadraticBasis_UV D k hk j
  · exact chargedQPQuadraticBasis_VV D k hk j

/-- Actual projected basis coefficient by linear extension of the
finite homogeneous monomial expansion (same product-basis convention
as JainPhysicalTensorProjection). -/
noncomputable def chargedQPQuadraticPhysicalCoeff (D : ℕ) (b : Fin 3)
    (H : ℂ[X]) (j : Fin (D+1)) : ℂ :=
  ∑ k : Fin (D+3), H.coeff k.val*chargedQPQuadraticBasisCoeff D k.val b.val j

theorem chargedQPQuadraticPhysicalCoeff_scaled (D : ℕ) (b : Fin 3)
    (H : ℂ[X]) (hH : H.natDegree≤D+2) (j : Fin (D+1)) :
    chargedQPQuadraticDen D*chargedQPQuadraticPhysicalCoeff D b H j=
      (chargedQPQuadraticOp D b H).coeff j.val := by
  classical
  have he := chargedCoefficientPolynomial_reconstruct (d:=D+3) H (by omega)
  conv_rhs => rw [←he]
  simp only [chargedCoefficientPolynomial,chargedQPQuadraticOp_sum,chargedQPQuadraticOp_Cmul,
    finset_sum_coeff,coeff_C_mul,chargedQPQuadraticPhysicalCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := chargedQPQuadraticOp_basis D k.val (by have hk := k.isLt; omega) b j
  rw [←h]
  ring

/-- All three exact component polynomials are projected as actual
orthogonal basis amplitudes, with one common nonzero scalar. -/
theorem chargedQPQuadraticPhysicalRow_scaled (D : ℕ) (F0 F1 F2 : ℂ[X])
    (h0 : F0.natDegree≤D+2) (h1 : F1.natDegree≤D+2) (h2 : F2.natDegree≤D+2)
    (j : Fin (D+1)) :
    chargedQPQuadraticDen D*(chargedQPQuadraticPhysicalCoeff D 0 F0 j+
      chargedQPQuadraticPhysicalCoeff D 1 F1 j+chargedQPQuadraticPhysicalCoeff D 2 F2 j)=
      (chargedQPAffineUU ((D+2:ℕ):ℂ) F0+
        chargedQPAffineUV ((D+2:ℕ):ℂ) F1+chargedQPAffineVV F2).coeff j.val := by
  rw [mul_add,mul_add,chargedQPQuadraticPhysicalCoeff_scaled D 0 F0 h0,
    chargedQPQuadraticPhysicalCoeff_scaled D 1 F1 h1,chargedQPQuadraticPhysicalCoeff_scaled D 2 F2 h2]
  simp [chargedQPQuadraticOp,coeff_add]

end FQHEResearch
