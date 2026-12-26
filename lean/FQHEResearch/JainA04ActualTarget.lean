import FQHEResearch.JainActualResidualSupport
import FQHEResearch.JainTargetTransportActual
import FQHEResearch.JainElectronicNativeNormalization

open scoped BigOperators
namespace FQHEResearch.JainA04ActualTarget
open FQHEResearch.JainTargetTransferModel
open FQHEResearch.JainLocalTransfer

theorem targetRows_allR_fixed (x z : ℝ) (n : ℕ) :
    targetRowProduct x n (fun _=>false) (z,0)=(z,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [targetRowProduct,rsRowStep] using ih

theorem targetRows_allR_nonempty (x : ℝ) (k : ℕ) (z : ℝ×ℝ) :
    targetRowProduct x (k+1) (fun _=>false) z=(z.1,0) := by
  simpa [targetRowProduct,rsRowStep] using targetRows_allR_fixed x z.1 k

end FQHEResearch.JainA04ActualTarget
