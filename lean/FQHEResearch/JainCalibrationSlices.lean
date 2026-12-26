import FQHEResearch.JainSixNestedNativeRank
import FQHEResearch.JainSixSlice
import FQHEResearch.JainActualLocalFunctional
import FQHEResearch.JainCalibrationActual

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixSlice
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainAdditiveGrade

noncomputable def ordinarySlice {n : ℕ} (hn : 3≤n) (p : ℕ)
    (e : Block n false→₀ℕ) (P : Poly n) : LocalPoly :=
  slice e (splitPoly hn (component (orderedDegree 6) (15*p+9) (particleMonomial n*P)))

noncomputable def spectator8 (p : ℕ) : Block 4 false→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>eq16Eight p false false i.val+1)

theorem shifted16_degree (p : ℕ) (hp : 0<p) (a b : Bool) :
    totalDegree6 (shifted16 p a b)=15*p+9 := by
  unfold totalDegree6 shifted16 exp6
  have he (i:Fin 6) : (Finsupp.equivFunOnFinite.symm (fun j : Fin 6=>eq16Six p a b (endpointColFrame j)+1)) i=eq16Six p a b (endpointColFrame i)+1 := by simpa only [Finsupp.equivFunOnFinite_apply] using (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin 6=>eq16Six p a b (endpointColFrame j)+1)) i)
  simp_rw [he]
  cases a <;> cases b <;>
    simp [Fin.sum_univ_succ,endpointColFrame,eq16Six,bit,
      FQHEResearch.JainOrderedParticle.particleEquiv,
      FQHEResearch.JainOrderedParticle.particleAt] <;> omega

theorem fullExp16_six (p : ℕ) (a b : Bool) :
    fullExp (by decide : 3≤3) (shifted16 p a b) 0 =
      exponentVector (fun c=>eq16Six p a b c+1) := by
  let d := exponentVector (fun c=>eq16Six p a b c+1)
  have hI : innerExp (by decide : 3≤3) d=shifted16 p a b := by
    ext i
    change eq16Six p a b (insideFrame (by decide : 3≤3) i).val+1=
      eq16Six p a b (endpointColFrame i)+1
    rfl
  have hO : outerExp d=0 := by
    ext i
    have h := i.prop
    have hi := i.val.1.isLt
    simp [FQHEResearch.JainSixSlaterSplit.sixCols] at h
  rw [← hI,← hO,full_splitExp]

theorem fullExp16_eight (p : ℕ) (a b : Bool) :
    fullExp (by decide : 3≤4) (shifted16 p a b) (spectator8 p) =
      exponentVector (fun c=>eq16Eight p a b c+1) := by
  let d := exponentVector (fun c=>eq16Eight p a b c+1)
  have hI : innerExp (by decide : 3≤4) d=shifted16 p a b := by
    ext i
    change eq16Eight p a b (insideFrame (by decide : 3≤4) i).val+1=
      eq16Six p a b (endpointColFrame i)+1
    fin_cases i <;> rfl
  have hO : outerExp d=spectator8 p := by
    ext i
    change eq16Eight p a b i.val+1=eq16Eight p false false i.val+1
    have h := i.prop
    have hi := i.val.1.isLt
    simp [FQHEResearch.JainSixSlaterSplit.sixCols] at h
    have h3 : i.val.1.val=3 := by omega
    simp [eq16Eight,h3]
  rw [← hI,← hO,full_splitExp]

theorem coeff_particle_shift {n : ℕ} (m : Part n→ℕ) (P : Poly n) :
    MvPolynomial.coeff (exponentVector (fun c=>m c+1)) (particleMonomial n*P)=
      MvPolynomial.coeff (exponentVector m) P := by
  unfold particleMonomial
  have he : exponentVector (fun c=>m c+1)=
      exponentVector (fun _ : Part n=>1)+exponentVector m := by
    ext c
    change m c+1=1+m c
    omega
  rw [he,MvPolynomial.coeff_monomial_mul]
  simp

/-- Actual N6 calibration coefficients, at every positive target p,
are precisely the four literal Eq16 evaluations of the actual slice. -/
theorem calibration6_coeff (p : ℕ) (hp : 0<p) (P : Poly 3) (a b : Bool) :
    MvPolynomial.coeff (shifted16 p a b) (ordinarySlice (by decide : 3≤3) p 0 P)=
      coeff6 p P a b := by
  unfold ordinarySlice
  rw [slice_coeff,splitPoly_coeff,coeff_component,fullExp_six_degree,shifted16_degree p hp,
    if_pos rfl,fullExp16_six,coeff_particle_shift]
  rfl

/-- Actual N8 calibration with the root spectator pair, exactly
as in the paper, not an arbitrary lower-particle probe. -/
theorem calibration8_coeff (p : ℕ) (hp : 0<p) (P : Poly 4) (a b : Bool) :
    MvPolynomial.coeff (shifted16 p a b) (ordinarySlice (by decide : 3≤4) p (spectator8 p) P)=
      coeff8 p P a b := by
  unfold ordinarySlice
  rw [slice_coeff,splitPoly_coeff,coeff_component,fullExp_six_degree,shifted16_degree p hp,
    if_pos rfl,fullExp16_eight,coeff_particle_shift]
  rfl

end FQHEResearch.JainCalibrationSlices
