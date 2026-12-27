import FQHEResearch.ChargedB02QHExactPairReadout
import FQHEResearch.ChargedB02OccupantDeterminant

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedB02PairChain_alt {a : ℕ} (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedTensorAlt (chargedB02PairChain n h z T) := by
  induction h with
  | zero => exact hAlt
  | succ h ih =>
    exact ih (Fin.tail z) _ (chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _)

theorem chargedB02EmptyWCross (q : ℕ) :
    (chargedWCross (chargedCenterProduct (∅ : Finset ℂ)) : MvPolynomial (Fin (q+1)) ℂ)=1 := by
  simp [chargedWCross,chargedCenterProduct,chargedLiftRow]

/-- Exact physical Eq8 readout for a chosen set of high-shell rows,
with nonempty unpaired part. Every factor is explicit: pair extraction
constant, remaining cross factors, full all-center Vandermonde and
high-shell B evaluation determinant. -/
theorem chargedB02QHPhysicalReadout_nonempty (κ : ℂ) (n h : ℕ)
    (z : Fin h→ℂ) (hz : Function.Injective z) (Z : Fin (n+1)→ℂ)
    (r : Fin h→Fin (n+h+3)) :
    MvPolynomial.eval Z (chargedB02PairReadout n h z
      (chargedProjectionLinear κ (chargedWedgeTensor (chargedB02OccupantMatrix n h r))
        ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2))) =
      chargedB02PairScalar κ h ∅ z *
      (∏ j,chargedB02LeftWeight κ n h j)*
      (Matrix.vandermonde (chargedB02AllCenters n h z Z)).det*
      (chargedB02HighNumeric z r).det*
      MvPolynomial.eval Z
        (chargedWCross (chargedCenterProduct (Finset.univ.image z))*
          ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2)) := by
  classical
  let T := chargedWedgeTensor (chargedB02OccupantMatrix n h r)
  have hAlt : chargedTensorAlt T := chargedWedgeTensor_alt _
  have hUalt := chargedB02PairChain_alt n h z T hAlt
  have hB := chargedB02Occupant_BKernel n h z r
  have he := chargedB02PairReadout_physical κ n h ∅ z hz (by simp) T hAlt
  rw [chargedB02EmptyWCross,one_mul,Finset.empty_union] at he
  change MvPolynomial.eval Z (chargedB02PairReadout n h z
    (chargedProjectionLinear κ T ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2)))=_
  rw [he,map_mul,MvPolynomial.eval_C,
    chargedB02ResidualProjection_eval κ Z _ hUalt hB,
    chargedB02PairChain_covector_eval n h z _ T hAlt]
  change _=_
  rw [chargedB02Occupant_covector_det]
  ring

end FQHEResearch
