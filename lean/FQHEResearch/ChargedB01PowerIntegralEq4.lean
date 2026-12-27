import FQHEResearch.ChargedB01PowerLiteralSphereInput

namespace FQHEResearch
open JainSphereChart JainSphereProjectionActual
open scoped BigOperators

noncomputable def chargedB01PowerIntegralCoeff {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (f g : I→Polynomial ℂ) (T : (Fin (q+1)→I)→ℂ)
    (j : Fin (q+1)→Fin (power*q+m+1)) : ℂ :=
  chargedB01TensorIntegral (q+1) (fun x φ=>
    star (∏ i,hol (power*q+m-(j i).val) (j i).val (x i) (φ i))*
      chargedB01PowerSphereInput power m f g T x φ) /
    ∏ i,chartInner (hol (power*q+m-(j i).val) (j i).val)
      (hol (power*q+m-(j i).val) (j i).val)

theorem chargedB01PowerIntegralCoeff_eq {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (f g : I→Polynomial ℂ) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) (j : Fin (q+1)→Fin (power*q+m+1)) :
    chargedB01PowerIntegralCoeff power m f g T j =
      chargedPowerPhysicalTensorCoeff (power:=power) T
        (chargedB01PhysicalLabelCoeff (power*q+m) f g) j := by
  unfold chargedB01PowerIntegralCoeff
  simp_rw [←chargedB01PowerExpandedInput_literal power m f g hfg]
  exact chargedB01PowerExpandedInput_projection _ _ _ _ _ _

/-- B.3: actual orthogonal product-mode coefficient polynomial for
all bounded physical spinor rows and every Jastrow exponent p, with
the exact (N_phi+2)^N common factor. This is the physical projection
binding, not yet the injection theorem on alternating tensors. -/
theorem chargedB01PowerIntegralEq4 {I : Type*} [Fintype I] {q : ℕ}
    (power m : ℕ) (f g : I→Polynomial ℂ) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) :
    MvPolynomial.C ((((power*q+m:ℕ):ℂ)+2)^(q+1))*
      (∑ j : Fin (q+1)→Fin (power*q+m+1),MvPolynomial.monomial
        (chargedExponentVector (fun i=>(j i).val))
          (chargedB01PowerIntegralCoeff power m f g T j)) =
      chargedQPProjectOnList
        (fun r=>chargedB01SpinorA ((power*q:ℕ):ℂ) (m:ℂ) (f r) (g r))
        (fun r=>chargedB01SpinorB (f r) (g r)) (fun _=>0) T
        (List.finRange (q+1)) ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power) := by
  simp_rw [chargedB01PowerIntegralCoeff_eq power m f g hfg]
  exact chargedB01PowerActualTensor_scaled power m f g hfg T

end FQHEResearch
