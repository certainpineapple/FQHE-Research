import FQHEResearch.JainSixCommonSums
import Mathlib.Tactic.FinCases

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCommonRows
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

/-- Genuine N=6 filled-shell row order: the final shifted row
is the upper (j=2,true) row. The lower j=3 row does NOT exist. -/
def endpointRowFrame : Fin 6 ≃ Part 3 where
  toFun i := ![((0:Fin 3),false),(1,false),(0,true),(2,false),(1,true),(2,true)] i
  invFun r := ⟨sortedRowIndex r,by
    rcases r with ⟨i,b⟩
    fin_cases i <;> cases b <;> decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by
    rcases r with ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl

def endpointColFrame : Fin 6 ≃ Part 3 := (particleEquiv 3).symm

def endpointPermEquiv : Equiv.Perm (Part 3) ≃ Equiv.Perm (Fin 6) where
  toFun π := endpointColFrame.trans (π.trans endpointColFrame.symm)
  invFun π := endpointColFrame.symm.trans (π.trans endpointColFrame)
  left_inv π := by apply Equiv.ext; intro i; simp
  right_inv π := by apply Equiv.ext; intro i; simp

theorem endpointPerm_sign (π : Equiv.Perm (Part 3)) :
    sign (endpointPermEquiv π)=sign π := by
  change sign (endpointColFrame.trans (π.trans endpointColFrame.symm))=_
  rw [← Equiv.trans_assoc]
  change sign (((endpointColFrame.symm).symm.trans π).trans endpointColFrame.symm)=_
  rw [sign_symm_trans_trans]

def endpointFamilyEquiv (q : ℕ) :
    (Fin q→Equiv.Perm (Part 3)) ≃ (Fin q→Equiv.Perm (Fin 6)) where
  toFun π f := endpointPermEquiv (π f)
  invFun π f := endpointPermEquiv.symm (π f)
  left_inv π := by funext f; exact endpointPermEquiv.symm_apply_apply (π f)
  right_inv π := by funext f; exact endpointPermEquiv.apply_symm_apply (π f)

theorem endpoint_label (i : Fin 6) :
    exponentLabel (endpointColFrame i)=i.val := by
  exact congrArg Fin.val (particleIndex_at (n:=3) i)

theorem endpoint_input {q : ℕ} (π : Fin q→Equiv.Perm (Part 3)) (i : Fin 6) :
    inputExponent π (endpointColFrame i)=localExponent (endpointFamilyEquiv q π) i := rfl

/-- Exact physical six-by-six output-restricted determinant at
n=3. The actual last row uses the genuine upper shell row. -/
theorem endpoint_matrix {q : ℕ} (M : ℝ) (π : Fin q→Equiv.Perm (Part 3))
    (m : Part 3→ℕ) :
    (outputRestrictedMatrix M π m).submatrix endpointRowFrame endpointColFrame =
      physicalSix (localExponent (endpointFamilyEquiv q π)) (fun i=>m (endpointColFrame i)) M true := by
  apply Matrix.ext
  intro i j
  change outputRestrictedMatrix M π m (endpointRowFrame i) (endpointColFrame j)=_
  unfold outputRestrictedMatrix physicalWeight
  simp only [Matrix.of_apply,endpoint_input]
  fin_cases i <;>
    simp [endpointRowFrame,physicalSix,rowLabel,rowAt] <;>
    (try simp only [show (3 : Fin 4).val=3 by decide]) <;>
    split_ifs <;> push_cast <;> ring

noncomputable def endpointSign : ℝ :=
  ((sign (endpointColFrame.trans endpointRowFrame.symm):ℤ):ℝ)

set_option maxRecDepth 4096 in
/-- Full actual N6 coefficient uses the same common two local
six functions as n≥4, with the single physical highest-row
linear combination (M−1)constant−Euler. In native flux
M=5q+1, its last row weight is exactly 5q−a. -/
theorem endpoint_native_common (q : ℕ) (M : ℝ) (mi : Fin 6→ℕ) :
    endpointSign*
      MvPolynomial.coeff (exponentVector (fun c=>mi (endpointColFrame.symm c)))
        (shiftedProjectedPolynomial 3 q M)=
      (M+2)^2*((M-1)*commonLocalSum q mi 1 0-commonLocalSum q mi 0 1) := by
  classical
  let m : Part 3→ℕ := fun c=>mi (endpointColFrame.symm c)
  change endpointSign* MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial 3 q M)=_
  rw [shiftedProjected_coeff_det,Finset.mul_sum]
  have hmi : (fun i=>m (endpointColFrame i))=mi := by
    funext i
    simp [m]
  calc
    _ = ∑ π : Fin q→Equiv.Perm (Part 3),vandermondeSign π*
        ((M+2)^2*((M-1)*(commonSix (localExponent (endpointFamilyEquiv q π)) mi 1 0).det-
          (commonSix (localExponent (endpointFamilyEquiv q π)) mi 0 1).det)) := by
      apply Finset.sum_congr rfl
      intro π _
      let A := outputRestrictedMatrix M π m
      have hD : endpointSign*(outputRestrictedMatrix M π m).det=(physicalSix (localExponent (endpointFamilyEquiv q π)) mi M true).det := by
        calc
          _ = (A.submatrix endpointRowFrame endpointColFrame).det := by unfold endpointSign; rw [determinant_frame_sign]
          _ = _ := by rw [show A.submatrix endpointRowFrame endpointColFrame=physicalSix (localExponent (endpointFamilyEquiv q π)) (fun i=>m (endpointColFrame i)) M true from endpoint_matrix M π m,hmi]
      rw [← mul_assoc,mul_comm endpointSign (vandermondeSign π),mul_assoc]
      rw [hD,physicalSix_two_directions]
      simp only [if_true]
      ring
    _ = _ := by
      have hs (π : Fin q→Equiv.Perm (Part 3)) :
          vandermondeSign π=∏ f,((sign (endpointFamilyEquiv q π f):ℤ):ℝ) := by
        unfold vandermondeSign
        apply Finset.prod_congr rfl
        intro f _
        change ((sign (π f):ℤ):ℝ)=((sign (endpointPermEquiv (π f)):ℤ):ℝ)
        rw [endpointPerm_sign]
      simp_rw [hs]
      unfold commonLocalSum
      rw [← (endpointFamilyEquiv q).sum_comp,← (endpointFamilyEquiv q).sum_comp]
      simp only [Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      ring

end FQHEResearch.JainSixEndpointNative
