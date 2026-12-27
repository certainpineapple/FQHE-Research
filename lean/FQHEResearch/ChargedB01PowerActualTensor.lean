import FQHEResearch.ChargedB01PowerTensorPolynomial
import FQHEResearch.ChargedB01ActualLinearCoeff

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Exact arbitrary-Jastrow-power projection of all bounded physical
spinor rows. Degree D=p(N−1)+m and common (D+2)^N normalization.
No particle parity condition enters. -/
theorem chargedB01PowerActualTensor_scaled {I : Type*} [Fintype I]
    {q : ℕ} (power m : ℕ)
    (f g : I→ℂ[X]) (hfg : ∀ r,chargedB01SpinorBounds m (f r) (g r))
    (T : (Fin (q+1)→I)→ℂ) :
    MvPolynomial.C ((((power*q+m:ℕ):ℂ)+2)^(q+1))*
      chargedPowerPhysicalTensorPolynomial (power:=power) T
        (chargedB01PhysicalLabelCoeff (power*q+m) f g)=
      chargedQPProjectOnList
        (fun r=>chargedB01SpinorA ((power*q:ℕ):ℂ) (m:ℂ) (f r) (g r))
        (fun r=>chargedB01SpinorB (f r) (g r)) (fun _=>0) T
        (List.finRange (q+1)) ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^power) := by
  apply chargedPowerPhysicalTensorPolynomial_scaled _ _ _ T _ (List.nodup_finRange _)
    (by intro i; simp) (P:=power*q) (power:=power) le_rfl
  · intro r k hk
    simpa only [chargedQPRowAction,zero_mul,add_zero] using
      chargedB01PhysicalRow_degree (power*q) m k (f r) (g r) hk (hfg r)
  · intro r k j hk
    simpa only [chargedQPRowAction,zero_mul,add_zero] using
      (chargedB01PhysicalLabelCoeff_scaled (power*q) m f g r k j).2

end FQHEResearch
