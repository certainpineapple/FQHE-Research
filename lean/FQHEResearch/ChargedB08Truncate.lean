import FQHEResearch.ChargedB08Ordinary
import FQHEResearch.ChargedB08Slater
import FQHEResearch.ChargedB05Ordinary
import FQHEResearch.JainA02FluxBasis

/-! Finite truncation on the output of arbitrary polynomial first-order
rows. Bounds are imposed only after adding up the determinants. -/

namespace FQHEResearch.Promotion
open Polynomial JainA02FluxBasis JainA05LocalRows JainA02OperatorDeterminant

variable {p q m : ℕ}

noncomputable def truncate (q D : ℕ) : State q →ₗ[ℂ] State q where
  toFun f := ∑ j : Fin (q+1) → Fin (D+1), MvPolynomial.monomial
    (configExponent j) (MvPolynomial.coeff (configExponent j) f)
  map_add' _ _ := by simp only [MvPolynomial.coeff_add,map_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [MvPolynomial.coeff_smul,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem truncate_eq {f : State q} {D : ℕ} (h : f ∈ FluxSpace q D) :
    truncate q D f = f := by
  have hv : vectorPoly (coeffVector (⟨f,h⟩ : FluxSpace q D)) = ⟨f,h⟩ := by
    apply coeffVector_injective
    rw [coeff_vectorPoly]
  have hr := congrArg Subtype.val hv
  simpa only [truncate,coeffVector,vectorPoly,LinearMap.coe_mk,AddHom.coe_mk,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,configMonomial,← map_smul,
    smul_eq_mul,mul_one] using hr

theorem lift_coeff (A : Fin (q+1) → ℂ[X]) {D : ℕ} (j : Fin (q+1) → Fin (D+1)) :
    MvPolynomial.coeff (configExponent j) (∏ i,chargedLiftRow i (A i)) =
      ∏ i, (A i).coeff (j i).val := by
  let M := D + ∑ i, (A i).natDegree
  have hM (i) : (A i).natDegree ≤ M :=
    le_trans (Finset.single_le_sum (f := fun i => (A i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (Nat.le_add_left _ _)
  exact chargedQPProductLift_coeff A hM (fun i => ⟨(j i).val,by unfold M; omega⟩)

theorem first_order (R : Fin (q+1) → Promotion.Op) (σ : Equiv.Perm (Fin (q+1)))
    (l : List (Fin (q+1))) (H : State q) :
    sweep (fun i => localRow (R (σ i)) i) l H =
      chargedQPSecondRowsApply (fun i => (R i).1) (fun i => (R i).2)
        (fun _ => 0) σ l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [sweep,chargedQPSecondRowsApply,ih,chargedSecondRowAt_zero_C]
    rfl

theorem sweep_coeff (R : Fin (q+1) → Promotion.Op) (σ : Equiv.Perm (Fin (q+1)))
    (j : Output p q m) :
    MvPolynomial.coeff (configExponent j)
      (sweep (fun i => localRow (R (σ i)) i) (List.finRange (q+1)) (chargedVandermonde^p)) =
      ∑ π : chargedPowerCopies p (q+1), chargedPowerCopySign π * ∏ i, action (p*q) m (R (σ i)) (input π i) (j i) := by
  rw [first_order,chargedVandermonde_power_expansion]
  simp only [chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  let A := fun i => (X:ℂ[X])^chargedPowerInputExponent π i
  have h : (∏ i, (MvPolynomial.X i : State q)^chargedPowerInputExponent π i) =
      ∏ i, chargedLiftRow i (A i) := by
    simp [A,chargedLiftRow]
  rw [h,chargedQPSecondRowsApply_lifts _ _ _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_toFinset,List.mem_finRange,if_true]
  rw [lift_coeff]
  simp only [chargedQPRowAction,zero_mul,add_zero]
  rfl

theorem truncate_localDet (R : Fin (q+1) → Promotion.Op) :
    truncate q (p*q+m) (localDet p R) = slater p (fun i => action (p*q) m (R i)) := by
  unfold slater truncate
  simp only [LinearMap.coe_mk,AddHom.coe_mk,localDet,operatorDet,signedSweep,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [sweep_coeff R _ (p:=p) (m:=m) j,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul,Finset.mul_sum,matrix,
    Matrix.of_apply,mul_left_comm]
  rfl

end FQHEResearch.Promotion
