import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainRealQuotientDescent

variable {V : Type*} [DecidableEq V]

noncomputable def realPartPoly (P : MvPolynomial V ℂ) : MvPolynomial V ℝ :=
  ∑ d∈P.support,MvPolynomial.monomial d (MvPolynomial.coeff d P).re

theorem coeff_realPartPoly (P : MvPolynomial V ℂ) (d : V →₀ ℕ) :
    MvPolynomial.coeff d (realPartPoly P)=(MvPolynomial.coeff d P).re := by
  classical
  unfold realPartPoly
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ hed
    simp [hed,Ne.symm hed]
  · intro hnot
    have he : MvPolynomial.coeff d P=0 :=
      not_ne_iff.mp (fun h=>hnot (MvPolynomial.mem_support_iff.mpr h))
    simp [he]

/-- Real part polynomial coefficient descends real coefficients
embedded into the actual complex polynomial ring. -/
theorem realPart_map (P : MvPolynomial V ℝ) :
    realPartPoly (MvPolynomial.map Complex.ofRealHom P)=P := by
  ext d
  rw [coeff_realPartPoly,MvPolynomial.coeff_map]
  simp

/-- Real part commutes with multiplication by an actual
real-coefficient multivariate polynomial, proved on convolution.
No claim that Complex.re is a ring homomorphism is made. -/
theorem realPart_real_mul (P : MvPolynomial V ℝ) (Q : MvPolynomial V ℂ) :
    realPartPoly (MvPolynomial.map Complex.ofRealHom P*Q)=P*realPartPoly Q := by
  classical
  ext d
  rw [coeff_realPartPoly,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [MvPolynomial.coeff_map,Complex.mul_re,coeff_realPartPoly]

/-- Divisibility by a real polynomial proven in the actual
complex polynomial domain descends to real coefficients. Thus
the B01 derivative provider over ℂ can prove A04's ℝ polynomial
divisibility without a new unverified derivative implementation. -/
theorem real_dvd_of_complex_dvd (P D : MvPolynomial V ℝ)
    (h : MvPolynomial.map Complex.ofRealHom D∣MvPolynomial.map Complex.ofRealHom P) :
    D∣P := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨realPartPoly Q,?_⟩
  have he := congrArg realPartPoly hQ
  rw [realPart_map,realPart_real_mul] at he
  exact he

end FQHEResearch.JainRealQuotientDescent
