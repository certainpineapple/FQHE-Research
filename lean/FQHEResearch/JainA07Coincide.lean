import FQHEResearch.JainA07Jet

/-! Collapse only after differentiating. The derivative of the
resulting univariate polynomial represents common translation. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02GlobalRaise

variable {k : ℕ}

noncomputable def coincide : P k →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun _ => Polynomial.X)

theorem coincide_C (c : ℂ) : coincide (C c : P k) = Polynomial.C c := by simp [coincide]

theorem coincide_X (i : Fin (k+1)) : coincide (X i : P k) = Polynomial.X := by simp [coincide]

theorem coincide_derivative (F : P k) :
    Polynomial.derivative (coincide F) = coincide (globalRaise F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [coincide_C,Polynomial.derivative_C,globalRaise_C,map_zero]
  | add F G hF hG => rw [map_add,map_add,hF,hG,globalRaise_add,map_add]
  | mul_X F i h =>
    rw [map_mul,Polynomial.derivative_mul,h,coincide_X,Polynomial.derivative_X,globalRaise_mul,
      globalRaise_X,map_add,map_mul,coincide_X,map_mul,map_one]

theorem coincide_zero (F : P k) : (coincide F).coeff 0 = coeff 0 F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [coincide_C]
  | add F G hF hG => rw [map_add,Polynomial.coeff_add,hF,hG,coeff_add]
  | mul_X F i h =>
    rw [map_mul,coincide_X,Polynomial.coeff_mul_X_zero]
    simp [← constantCoeff_eq]

noncomputable def D (a : Label k) (F : P k) :=
  Polynomial.C (factorials a)⁻¹ * coincide (jet a F)

theorem D_coeff_zero (a : Label k) (F : P k) : (D a F).coeff 0 = coeff a F := by
  rw [D,Polynomial.coeff_C_mul,coincide_zero,jet_zero,inv_mul_cancel_left₀ (factorials_ne _)]

theorem D_derivative (a : Label k) (F : P k) :
    Polynomial.derivative (D a F) = D a (globalRaise F) := by
  rw [D,Polynomial.derivative_C_mul,coincide_derivative,jet_raise,D]

end FQHEResearch.JainA07