import FQHEResearch.JainLocalTransfer
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity

open Polynomial
open scoped Polynomial BigOperators

namespace FQHEResearch.JainPairPrefix

open FQHEResearch.JainLocalTransfer

/-- One homogeneous pair after dehomogenizing the later variable to 1:
the exact pair-local Vandermonde power. -/
noncomputable def pairKernel (q : ℕ) : ℝ[X] := (1-X)^q

theorem pairKernel_coeff_zero (q : ℕ) : (pairKernel q).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [pairKernel]

theorem pairKernel_coeff_one (q : ℕ) : (pairKernel q).coeff 1 = -(q : ℝ) := by
  induction q with
  | zero =>
    rw [pairKernel, pow_zero, ← Polynomial.C_1, Polynomial.coeff_C] <;> norm_num
  | succ q ih =>
    change ((1-X)^(q+1) : ℝ[X]).coeff 1 = -((q+1 : ℕ) : ℝ)
    rw [pow_succ', sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    change (pairKernel q).coeff 1-(pairKernel q).coeff 0 = -((q+1 : ℕ) : ℝ)
    rw [ih, pairKernel_coeff_zero, Nat.cast_succ]
    ring

/-- Mark every actual Vandermonde monomial by its split coordinate
w/q. This is a finite polynomial constructed via coefficient
extraction from (1-X)^q, not an assumed three-point measure. -/
noncomputable def markedKernel (q : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ w ∈ Finset.range (q+1),
    Polynomial.monomial w ((pairKernel q).coeff w*f ((w : ℝ)/(q : ℝ)))

theorem markedKernel_coeff (q k : ℕ) (hk : k ≤ q) (f : ℝ → ℝ) :
    (markedKernel q f).coeff k =
      (pairKernel q).coeff k*f ((k : ℝ)/(q : ℝ)) := by
  classical
  unfold markedKernel
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    simp [hik, Ne.symm hik]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- The two possible row assignments in a prefix-saturated pair:
the direct assignment gives no shift; exchanging the row labels
shifts the earlier dehomogenized exponent by one, swaps the fraction
u to 1-u, and changes the sign. This is the local signed polynomial,
not yet the theorem that every full Slater determinant reduces to it. -/
noncomputable def markedPairBlock (q : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  markedKernel q f-X*markedKernel q (fun u => f (1-u))

theorem markedPairBlock_R (q : ℕ) (f : ℝ → ℝ) :
    (markedPairBlock q f).coeff 0 = f 0 := by
  rw [markedPairBlock, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
    markedKernel_coeff q 0 (Nat.zero_le q), pairKernel_coeff_zero]
  simp

/-- Line 139: the S operation extracts the linear coefficient of
the actual local polynomial; it has precisely the signed weights
-q at 1/q and -1 at 1, including the coincident-node case q=1. -/
theorem markedPairBlock_S (q : ℕ) (hq : 0 < q) (f : ℝ → ℝ) :
    (markedPairBlock q f).coeff 1 =
      -(q : ℝ)*f (1/(q : ℝ))-f 1 := by
  rw [markedPairBlock, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
    markedKernel_coeff q 1 hq, markedKernel_coeff q 0 (Nat.zero_le q),
    pairKernel_coeff_one, pairKernel_coeff_zero]
  simp

/-- Actual polynomial coefficient operation D=S+(q+1)R equals
the accepted normalized D weighted sum, not a new definition of it. -/
theorem markedPairBlock_D (q : ℕ) (hq : 0 < q) (f : ℝ → ℝ) :
    (markedPairBlock q f).coeff 1+((q : ℝ)+1)*(markedPairBlock q f).coeff 0 =
      dWeight (q : ℝ) f := by
  rw [markedPairBlock_S q hq, markedPairBlock_R]
  unfold dWeight
  ring

/-- The first two coefficient convolution laws for an arbitrary
one-variable polynomial. This is an actual coefficient calculation
in the polynomial ring. -/
theorem polynomial_coeff_one_mul (P Q : ℝ[X]) :
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0,1),(1,0)} by decide]
  simp

theorem delta_mul_first_two (k : ℕ) (P : ℝ[X]) :
    (pairKernel k*P).coeff 0 = P.coeff 0 ∧
    (pairKernel k*P).coeff 1 = P.coeff 1-(k : ℝ)*P.coeff 0 := by
  constructor
  · rw [Polynomial.mul_coeff_zero, pairKernel_coeff_zero, one_mul]
  · rw [polynomial_coeff_one_mul, pairKernel_coeff_zero,pairKernel_coeff_one]
    ring

/-- Eq. (7), line 135: remultiplying the dehomogenized residual pair
by (1-X)^(p-1) gives R=r, S=c-(p-1)r, and D=c+2r.
This exact local identity is independent of p; cross-pair saturation
and the residual polynomial construction are separate obligations. -/
theorem delta_pair_D_invariant (p : ℕ) (hp : 1 ≤ p) (P : ℝ[X]) :
    (pairKernel (p-1)*P).coeff 0 = P.coeff 0 ∧
    (pairKernel (p-1)*P).coeff 1+
      ((p : ℝ)+1)*(pairKernel (p-1)*P).coeff 0 = P.coeff 1+2*P.coeff 0 := by
  constructor
  · exact (delta_mul_first_two (p-1) P).1
  · rw [(delta_mul_first_two (p-1) P).1,(delta_mul_first_two (p-1) P).2,
      Nat.cast_sub hp,Nat.cast_one]
    ring

/-- Actual two-row minor of Eq. (9) at a repeated displacement j:
the columns are labeled by the two input exponents a,b. -/
noncomputable def repeatedRowMinor (M j a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k =>
    if i = 0 then (M+1-(if k = 0 then a else b)-j)
    else (if k = 0 then a else b)+j+1

theorem repeatedRowMinor_det (M j a b : ℝ) :
    (repeatedRowMinor M j a b).det = (M+2)*(b-a) := by
  rw [Matrix.det_fin_two]
  simp [repeatedRowMinor]
  ring

/-- Line 141: exact neighboring two-row determinant factor before
dividing by the common nonzero (M+2)q. -/
theorem neighboring_minor (M j q u v : ℝ) :
    (repeatedRowMinor M j
      (2*q*j+q-q*u) (2*q*(j+1)+q*v)).det =
      (M+2)*q*(1+u+v) := by
  rw [repeatedRowMinor_det]
  ring

/-- Left endpoint's two allowed row placements with their actual
constant/linear Vandermonde coefficients and derivative weights.
The remaining ordinary-row label is q-1 or 0. -/
noncomputable def endpointWeight (q : ℕ) (f : ℝ → ℝ) : ℝ :=
  (pairKernel q).coeff 1*f ((q : ℝ)-1) -
    (q : ℝ)*(pairKernel q).coeff 0*f 0

theorem endpointWeight_affine (q : ℕ) (a b : ℝ) :
    endpointWeight q (fun v => a+b*v) =
      -2*(q : ℝ)*(a+b*((q : ℝ)-1)/2) := by
  rw [endpointWeight,pairKernel_coeff_one,pairKernel_coeff_zero]
  ring

/-- The normalized difference between the next input exponent and
the averaged endpoint column gives exactly X/2+u, as in line 141. -/
theorem endpoint_difference (q u : ℝ) (hq : q ≠ 0) :
    (2*q+q*u-(q-1)/2)/q = parameter q/2+u := by
  unfold parameter
  field_simp [hq]
  <;> ring

end FQHEResearch.JainPairPrefix
