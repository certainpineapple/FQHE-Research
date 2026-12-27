import FQHEResearch.JainA04LiteralMatrices

namespace FQHEResearch.JainA04Original
open FQHEResearch.JainA04ActualTarget
open FQHEResearch.JainA04LiteralMatrices
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainLocalTransfer

/-- Extend an arbitrary original internal word by the fixed
residual endpoint flags; actual physicalWord forces both
physical endpoint flags true as required by Eq7. -/
def extendWord {k : ℕ} (w : Fin k→Bool) (i : Fin (k+2)) : Bool :=
  if h : 0 < i.val ∧ i.val < k+1 then
    w ⟨i.val-1,by omega⟩
  else false

theorem extend_valid {k : ℕ} (w : Fin k→Bool) :
    validWord (active k) (extendWord w) := by
  intro i hi
  have h : ¬(0 < i.val ∧ i.val < k+1) := by simpa [active] using hi
  exact dif_neg h

theorem extend_internal {k : ℕ} (w : Fin k→Bool) :
    internalWord (extendWord w)=w := by
  funext i
  have hi := i.isLt
  have h : 0 < (Fin.castSucc i.succ : Fin (k+2)).val ∧
      (Fin.castSucc i.succ : Fin (k+2)).val < k+1 := by
    change 0 < i.val+1 ∧ i.val+1 < k+1
    omega
  unfold internalWord extendWord
  rw [dif_pos h]
  congr 1

/-- Literal original A04 proposition, exact independent q>0,
p=2, n=k+3≥3, arbitrary n−2-letter internal word. The same
actual ordinary projected polynomial and same actual root
coefficient are used for all words. -/
theorem actual_original_A04 (k q : ℕ) (hq : 0<q) :
    ∃ Q : Poly (k+3),
      unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
        (orderedVandermonde (k+3))^(q-1)*Q ∧
      let Y := orderedVandermonde (k+3)*Q
      let root := MvPolynomial.coeff
        (exponentVector (physicalExponent (extendWord (fun _ : Fin (k+1)=>false)))) Y
      root ≠ 0 ∧
      ∀ w : Fin (k+1)→Bool,
        MvPolynomial.coeff (exponentVector (physicalExponent (extendWord w))) Y / root =
        Matrix.dotProduct
          (Matrix.vecMul (rowVector (parameter (q:ℝ),2-parameter (q:ℝ)))
            (orderedMatrixProduct (parameter (q:ℝ)) (k+1) w))
          (endpointColumn (parameter (q:ℝ))) / (parameter (q:ℝ))^2 := by
  obtain ⟨Q,hQ,hcoef⟩ := actual_A04_normalized k q hq
  refine ⟨Q,hQ,?_⟩
  dsimp only
  let r := extendWord (fun _ : Fin (k+1)=>false)
  have hr : validWord (active (k+1)) r := extend_valid _
  have hri : internalWord r=(fun _=>false) := extend_internal _
  refine ⟨(hcoef r r hr hr hri).1,?_⟩
  intro w
  have h := (hcoef (extendWord w) r (extend_valid w) hr hri).2
  rw [extend_internal] at h
  simpa only [unitLeft,targetScalar_literal] using h

end FQHEResearch.JainA04Original
