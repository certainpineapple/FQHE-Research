import FQHEResearch.JainA05RankStabilityEulerExpansion
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Paper I, §11. Polynomial rescaling removes all negative
exponents from the finite Euler coefficients. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior

variable {R : Type*} [CommRing R]

noncomputable def scaled (w : R) : R[X] →+* R[X] := eval₂RingHom C (C w * X)

theorem scaled_C (w c : R) : scaled w (C c) = C c := by
  simp [scaled]

theorem scaled_X (w : R) : scaled w X = C w * X := by
  simp [scaled]

theorem scaled_coeff (w : R) (F : R[X]) (d : ℕ) :
    (scaled w F).coeff d = w^d * F.coeff d := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, coeff_add, hF, hG, coeff_add, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scaled_C, scaled_X, mul_pow,
      coeff_C_mul, ← map_pow, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [h]
      ring
    · simp

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

noncomputable def except (w : J → R) (j : J) : R :=
  ∏ k ∈ Finset.univ.erase j, w k

theorem except_mul (w : J → R) (j : J) : w j * except w j = ∏ k, w k :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ j)

noncomputable def crossPoly (z : I → R) (w : J → R) (p : ℕ) : R[X] :=
  (∏ i, ∏ j, (C (w j) - C (z i)*X))^p

noncomputable def crossAtom (z : I → R) (w : J → R) (a : I × J) : R :=
  z a.1 * except w a.2

theorem scaled_crossPoly (z : I → R) (w : J → R) (p : ℕ) :
    scaled (∏ j, w j) (crossPoly z w p) =
      C ((∏ j, w j)^(p*Fintype.card I)) * unitCross (crossAtom z w) p := by
  have he (i j) : scaled (∏ k, w k) (C (w j)-C (z i)*X) =
      C (w j) * (1-C (crossAtom z w (i,j))*X) := by
    rw [map_sub, map_mul, scaled_C, scaled_C, scaled_X, ← except_mul w j, map_mul,
      crossAtom, map_mul]
    ring
  rw [crossPoly, map_pow, unitCross, Fintype.prod_prod_type]
  simp only [map_prod, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    mul_pow, Nat.mul_comm p, pow_mul, map_pow]

theorem crossPoly_coeff (z : I → R) (w : J → R) (p d : ℕ) :
    (∏ j, w j)^d * (crossPoly z w p).coeff d =
      (∏ j, w j)^(p*Fintype.card I) * (unitCross (crossAtom z w) p).coeff d := by
  rw [← scaled_coeff, scaled_crossPoly, coeff_C_mul]

end FQHEResearch.JainA05RankStability.Exterior
