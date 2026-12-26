import FQHEResearch.JainCalibrationSlices
import FQHEResearch.JainSixNestedDelta

open MvPolynomial
namespace FQHEResearch.JainEndpointSliceRank
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixSlice
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainAdditiveGrade

theorem endpoint_fullExp (d : Fin 6→₀ℕ) :
    fullExp (by decide : 3≤3) d 0 =
      exponentVector (fun c=>d (endpointColFrame.symm c)) := by
  let a := exponentVector (fun c=>d (endpointColFrame.symm c))
  have hi : innerExp (by decide : 3≤3) a=d := by
    ext i
    change d (endpointColFrame.symm (insideFrame (by decide : 3≤3) i).val)=d i
    have he : (insideFrame (by decide : 3≤3) i).val=endpointColFrame i := rfl
    rw [he,Equiv.symm_apply_apply]
  have ho : outerExp a=0 := by
    ext i
    have h := i.prop
    have hi := i.val.1.isLt
    simp [sixCols] at h
  have hh:=full_splitExp (by decide : 3≤3) a
  rw [hi,ho] at hh
  exact hh

/-- The genuine N6 calibration at native q belongs to the same
two common six-variable polynomial directions as every n≥4.
Its absent lower final row is accounted for in the accepted
endpoint_native_common theorem. -/
theorem endpoint_native_slice_rank (q : ℕ) :
    ∃ a b : ℝ,
      ordinarySlice (by decide : 3≤3) q 0
        (unshiftedProjectedPolynomial 3 q (physicalM 3 q))=
      a•directionPoly q 1 0+b•directionPoly q 0 1 := by
  let M := physicalM 3 q
  let a := endpointSign*(M+2)^2*(M-1)
  let b := -(endpointSign*(M+2)^2)
  have hs : endpointSign*endpointSign=1 := by
    unfold endpointSign
    exact finSix_sign_square _
  refine ⟨a,b,?_⟩
  ext d
  unfold ordinarySlice
  rw [← shifted_eq_particleMonomial_mul,slice_coeff,splitPoly_coeff,coeff_component,fullExp_six_degree]
  simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_smul,directionPoly_coeff]
  by_cases hd : totalDegree6 d=sixDegree q
  · have he : totalDegree6 d=15*q+9 := hd
    rw [if_pos he,if_pos hd,if_pos hd,endpoint_fullExp]
    have h := endpoint_native_common q M (fun i=>d i)
    change endpointSign*MvPolynomial.coeff
      (exponentVector (fun c=>d (endpointColFrame.symm c)))
      (shiftedProjectedPolynomial 3 q M)=_ at h
    change _=a*commonLocalSum q (fun i=>d i) 1 0+b*commonLocalSum q (fun i=>d i) 0 1
    calc
      _ = endpointSign*(endpointSign*MvPolynomial.coeff
          (exponentVector (fun c=>d (endpointColFrame.symm c)))
          (shiftedProjectedPolynomial 3 q M)) := by rw [← mul_assoc,hs,one_mul]
      _ = _ := by rw [h]; unfold a b; ring
  · have he : totalDegree6 d≠15*q+9 := hd
    rw [if_neg he,if_neg hd,if_neg hd]
    simp

end FQHEResearch.JainEndpointSliceRank
