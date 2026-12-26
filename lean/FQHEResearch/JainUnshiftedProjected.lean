import FQHEResearch.JainProjectedCoefficient
import Mathlib.Algebra.MvPolynomial.CommRing

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

noncomputable def termWeight {n q : ℕ} (M : ℝ)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool)) : ℝ :=
  vandermondeSign π*(sign σ • ∏ i,
    physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i)

def unshiftedOutput {n q : ℕ}
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (i : Fin n × Bool) : ℕ := shiftedOutput π σ i-1

/-- A zero shifted exponent would correspond to an unphysical
negative power; its actual Eq9 row weight vanishes identically.
This is the exact justification for removing the common factor of
all particle variables in the full projected polynomial. -/
theorem termWeight_zero_of_shifted_zero {n q : ℕ} (M : ℝ)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (c : Fin n × Bool) (hc : shiftedOutput π σ c=0) :
    termWeight M π σ=0 := by
  have ha : inputExponent π c=0 := by unfold shiftedOutput at hc; omega
  have hr : (rowLabel (σ c)).val=0 := by unfold shiftedOutput at hc; omega
  have hw : physicalWeight M (fun i => (inputExponent π i : ℝ)) (σ c) c=0 := by
    rcases hσ : σ c with ⟨j,b⟩
    rw [hσ] at hr
    cases b
    · have hj : j.val=0 := by simpa [rowLabel] using hr
      simp [physicalWeight,ha,hσ,hj]
    · simp [rowLabel] at hr
  have hz : (∏ i,physicalWeight M (fun c => (inputExponent π c : ℝ)) (σ i) i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) hw
  simp [termWeight,hz]

noncomputable def unshiftedProjectedPolynomial (n q : ℕ) (M : ℝ) :
    MvPolynomial (Fin n × Bool) ℝ :=
  ∑ π : Fin q → Equiv.Perm (Fin n × Bool),
    ∑ σ : Equiv.Perm (Fin n × Bool),
      MvPolynomial.monomial (exponentVector (unshiftedOutput π σ)) (termWeight M π σ)

noncomputable def particleMonomial (n : ℕ) : MvPolynomial (Fin n × Bool) ℝ :=
  MvPolynomial.monomial (exponentVector (fun _ : Fin n × Bool => 1)) 1

/-- Literal polynomial identity removing exactly one common
particle variable from every physical nonzero term, with no
negative-power or Laurent assumption. -/
theorem shifted_eq_particleMonomial_mul (n q : ℕ) (M : ℝ) :
    shiftedProjectedPolynomial n q M=particleMonomial n*unshiftedProjectedPolynomial n q M := by
  classical
  unfold shiftedProjectedPolynomial particleMonomial unshiftedProjectedPolynomial
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  change MvPolynomial.monomial (exponentVector (shiftedOutput π σ)) (termWeight M π σ)=_
  rw [MvPolynomial.monomial_mul,one_mul]
  by_cases h : ∃ c,shiftedOutput π σ c=0
  · obtain ⟨c,hc⟩ := h
    simp [termWeight_zero_of_shifted_zero M π σ c hc]
  · have he : exponentVector (shiftedOutput π σ)=exponentVector (fun _ : Fin n×Bool=>1)+exponentVector (unshiftedOutput π σ) := by
      ext c
      change shiftedOutput π σ c=1+(shiftedOutput π σ c-1)
      have hc : shiftedOutput π σ c≠0 := fun h0=>h ⟨c,h0⟩
      omega
    rw [he]

/-- Actual unshifted electronic coefficient is exactly the shifted
one at its physical exponent plus one per particle. -/
theorem coeff_shifted_unshifted (n q : ℕ) (M : ℝ) (m : Fin n × Bool → ℕ) :
    MvPolynomial.coeff (exponentVector (fun c => m c+1)) (shiftedProjectedPolynomial n q M)=
      MvPolynomial.coeff (exponentVector m) (unshiftedProjectedPolynomial n q M) := by
  classical
  rw [shifted_eq_particleMonomial_mul]
  unfold particleMonomial
  have he : exponentVector (fun c => m c+1)=
      exponentVector (fun _ : Fin n × Bool => 1)+exponentVector m := by
    ext c
    change m c+1=1+m c
    omega
  rw [he,MvPolynomial.coeff_monomial_mul]
  simp

end FQHEResearch.JainUnshiftedProjected
