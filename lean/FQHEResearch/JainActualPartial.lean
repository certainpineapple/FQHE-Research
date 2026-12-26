import FQHEResearch.ChargedPartialDerivative
import FQHEResearch.JainOrderedParticle
import FQHEResearch.JainRowDerivativeLoss

open MvPolynomial
namespace FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainRowDerivativeLoss

abbrev CPoly (n : ℕ) := MvPolynomial (Fin n × Bool) ℂ

/-- Reuse the actual kernel-verified B01 chargedPartial on the
ordered particle indices. n=t+1 gives a nonempty Fin(2n) and
the exact finSuccEquiv-compatible index 2t+1. -/
noncomputable def particleComplexEquiv (t : ℕ) :
    CPoly (t+1) ≃ₐ[ℂ] MvPolynomial (Fin ((2*t+1)+1)) ℂ :=
  MvPolynomial.renameEquiv ℂ (particleEquiv (t+1))

noncomputable def partialAt (t : ℕ) (i : Fin (t+1) × Bool)
    (P : CPoly (t+1)) : CPoly (t+1) :=
  (particleComplexEquiv t).symm
    (FQHEResearch.chargedPartial (particleIndex i) (particleComplexEquiv t P))

/-- Exact actual B01 derivative laws transported to this paper's
pair particle labels, no assumed partial derivative operator. -/
theorem partial_laws (t : ℕ) : PartialLaws (partialAt t) := by
  let E := particleComplexEquiv t
  constructor
  · intro i P Q
    apply E.injective
    change E (E.symm (FQHEResearch.chargedPartial (particleIndex i) (E (P+Q))))=
      E (E.symm (FQHEResearch.chargedPartial (particleIndex i) (E P))+
        E.symm (FQHEResearch.chargedPartial (particleIndex i) (E Q)))
    simp [FQHEResearch.chargedPartial_add]
  · intro i P Q
    apply E.injective
    change E (E.symm (FQHEResearch.chargedPartial (particleIndex i) (E (P*Q))))=
      E (E.symm (FQHEResearch.chargedPartial (particleIndex i) (E P))*Q+
        P*E.symm (FQHEResearch.chargedPartial (particleIndex i) (E Q)))
    simp [FQHEResearch.chargedPartial_mul]
  · intro i r
    unfold partialAt
    have he : (particleComplexEquiv t) (MvPolynomial.C r)=MvPolynomial.C r := by
      simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply]
    rw [he,FQHEResearch.chargedPartial_C,map_zero]
  · intro i j
    unfold partialAt
    have he : (particleComplexEquiv t) (MvPolynomial.X j)=MvPolynomial.X (particleIndex j) := by
      simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply,particleEquiv] <;> rfl
    rw [he,FQHEResearch.chargedPartial_X]
    by_cases h : j=i
    · subst j
      simp
    · have hh : particleIndex j≠particleIndex i := (particleEquiv (t+1)).injective.ne h
      simp [h,hh]

end FQHEResearch.JainActualPartial
