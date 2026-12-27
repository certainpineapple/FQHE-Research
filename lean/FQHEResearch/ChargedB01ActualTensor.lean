import FQHEResearch.ChargedB01ActualLinearCoeff
import FQHEResearch.ChargedB02QPPhysicalTensorPolynomial

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- For arbitrary coefficient tensors (in particular all alternating
tensors, not simply-selected determinants), the physical projected
sphere coefficient polynomial times the exact common scalar equals
the same differential tensor action with zero second derivative. -/
theorem chargedB01ActualTensor_scaled {I : Type*} [Fintype I]
    {q : ℕ} (P m : ℕ) (hP : 2*q≤P)
    (f g : I→ℂ[X]) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) :
    MvPolynomial.C ((((P+m:ℕ):ℂ)+2)^(q+1))*
      chargedQPPhysicalTensorPolynomial T (chargedB01PhysicalLabelCoeff (P+m) f g)=
      chargedQPProjectOnList
        (fun r=>chargedB01SpinorA (P:ℂ) (m:ℂ) (f r) (g r))
        (fun r=>chargedB01SpinorB (f r) (g r)) (fun _=>0) T
        (List.finRange (q+1)) ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2) := by
  apply chargedQPPhysicalTensorPolynomial_scaled _ _ _ T _ (List.nodup_finRange _) (by intro i; simp) hP
  · intro r k hk
    simpa only [chargedQPRowAction,zero_mul,add_zero] using
      chargedB01PhysicalRow_degree P m k (f r) (g r) hk (hfg r)
  · intro r k j hk
    simpa only [chargedQPRowAction,zero_mul,add_zero] using
      (chargedB01PhysicalLabelCoeff_scaled P m f g r k j).2

end FQHEResearch
