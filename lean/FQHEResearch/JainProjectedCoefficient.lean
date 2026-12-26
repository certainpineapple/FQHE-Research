import FQHEResearch.JainSlaterFactor
import Mathlib.Algebra.MvPolynomial.CommRing

open Matrix Equiv Equiv.Perm
open scoped BigOperators

namespace FQHEResearch.JainProjectedCoefficient

open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

/-- Natural exponent label before projection, in the actual particle
basis of n ordered pairs. -/
def exponentLabel {n : ℕ} (i : Fin n × Bool) : ℕ :=
  2*i.1.val+(if i.2 then 1 else 0)

def inputExponent {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (i : Fin n × Bool) : ℕ :=
  ∑ f,exponentLabel (π f i)

/-- A common extra factor of every particle variable makes all
projected exponents nonnegative. rowLabel=δ+1, hence this is
exactly the shifted output exponent of the projected monomial. -/
def shiftedOutput {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (σ : Equiv.Perm (Fin n × Bool)) (i : Fin n × Bool) : ℕ :=
  inputExponent π i+(rowLabel (σ i)).val

noncomputable def vandermondeSign {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool)) : ℝ :=
  ∏ f,((sign (π f) : ℤ) : ℝ)

noncomputable def exponentVector {n : ℕ} (m : Fin n × Bool → ℕ) :
    (Fin n × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m

/-- Full finite signed polynomial expansion of the projected Slater
monomial formula Eq.(9), with the common extra particle-variable
factor and common projection multiplier omitted. All permutations
of all q Vandermonde copies and of the Slater rows are included,
with their actual signs and exponent-dependent row weights.
This is a concrete multivariate polynomial, not a postulated
coefficient functional. -/
noncomputable def shiftedProjectedPolynomial (n q : ℕ) (M : ℝ) :
    MvPolynomial (Fin n × Bool) ℝ :=
  ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
    ∑ σ : Equiv.Perm (Fin n × Bool),
      MvPolynomial.monomial (exponentVector (shiftedOutput π σ))
        (vandermondeSign π*(sign σ • ∏ i,
          physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i))

/-- Actual coefficient of this polynomial is exactly the signed
sum of all permutation terms with matching output exponents.
No saturation or reduced pair model is assumed here. -/
theorem shiftedProjected_coeff (n q : ℕ) (M : ℝ)
    (m : Fin n × Bool → ℕ) :
    MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M) =
      ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
        ∑ σ : Equiv.Perm (Fin n × Bool),
          if ∀ i,shiftedOutput π σ i=m i then
            vandermondeSign π*(sign σ • ∏ i,
              physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i)
          else 0 := by
  classical
  unfold shiftedProjectedPolynomial
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i,shiftedOutput π σ i=m i
  · have he : exponentVector (shiftedOutput π σ)=exponentVector m := congrArg exponentVector (funext h)
    simp [h,he]
  · have he : exponentVector (shiftedOutput π σ)≠exponentVector m := by
      intro he
      apply h
      have hfun := Finsupp.equivFunOnFinite.symm.injective he
      exact congrFun hfun
    rw [if_neg h]
    simp [he,Ne.symm he]

/-- For fixed q Vandermonde permutations, construct the actual
restricted Slater matrix by matching requested output exponents,
without choosing a row orientation or assuming valid nonnegative
differences. Disallowed entries are exactly zero. -/
noncomputable def outputRestrictedMatrix {n q : ℕ} (M : ℝ)
    (π : Fin q → Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  fun r c =>
    if inputExponent π c+(rowLabel r).val=m c then
      physicalWeight M (fun j => (inputExponent π j : ℝ)) r c else 0

/-- The exact Slater-permutation sum in the coefficient is its
restricted determinant. Thus the global coefficient equals a sum
of actual determinants over the q Vandermonde copies, with no
loss of signs and no omitted incompatible row terms. -/
theorem shiftedProjected_coeff_det (n q : ℕ) (M : ℝ)
    (m : Fin n × Bool → ℕ) :
    MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M) =
      ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
        vandermondeSign π*(outputRestrictedMatrix M π m).det := by
  classical
  rw [shiftedProjected_coeff]
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.det_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i,shiftedOutput π σ i=m i
  · simp only [if_pos h]
    have hp : (∏ i,physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i) =
        ∏ i,outputRestrictedMatrix M π m (σ i) i := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : inputExponent π i+(rowLabel (σ i)).val=m i := h i
      simp [outputRestrictedMatrix,hi]
    rw [hp]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : (∏ j,outputRestrictedMatrix M π m (σ j) j)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        have hj : ¬ inputExponent π i+(rowLabel (σ i)).val=m i := hi
        simp [outputRestrictedMatrix,hj])
    rw [if_neg h,hz]
    simp

/-- When a fixed column orientation describes its desired shift,
the output-restricted matrix is the actual orientation matrix
whose signed fiber factorization was proved separately. -/
theorem restrictedMatrix_eq_oriented {n q : ℕ} (M : ℝ)
    (π : Fin q → Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (o : Fin n → Equiv.Perm Bool)
    (h : ∀ c,m c=inputExponent π c+(columnLabel o c).val) :
    outputRestrictedMatrix M π m =
      orientedMatrix M (fun c => (inputExponent π c : ℝ)) o := by
  ext r c
  have he : inputExponent π c+(rowLabel r).val=m c ↔
      rowLabel r=columnLabel o c := by
    rw [h c]
    constructor
    · intro he
      exact Fin.ext (Nat.add_left_cancel he)
    · intro he
      rw [he]
  simp [outputRestrictedMatrix,orientedMatrix,JainSlaterGroups.restrictedSlater,he]

end FQHEResearch.JainProjectedCoefficient
