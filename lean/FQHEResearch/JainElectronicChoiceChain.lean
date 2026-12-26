import FQHEResearch.JainElectronicRequestedWord
import FQHEResearch.JainElectronicNativeTransfer
import FQHEResearch.JainElectronicGlobalChain

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicExactGlobalCount
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicBooleanFrame
open FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainElectronicChainFactors
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainVandermondePairSum
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSlaterFrame

theorem bitPerm_symm_false (b : Bool) : (bitPerm b).symm false=b := by
  cases b <;> simp [bitPerm,Equiv.swap_apply_left]

noncomputable def orientationEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Equiv.Perm Bool) where
  toFun b i := bitPerm (b i)
  invFun o i := boolPermEquiv.symm (o i)
  left_inv b := by
    funext i
    have he (h : Bool) : bitPerm h=boolPermEquiv h := by cases h <;> rfl
    change boolPermEquiv.symm (bitPerm (b i))=b i
    rw [he,Equiv.symm_apply_apply]
  right_inv o := by
    funext i
    have he (h : Bool) : bitPerm h=boolPermEquiv h := by cases h <;> rfl
    change bitPerm (boolPermEquiv.symm (o i))=o i
    rw [he,Equiv.apply_symm_apply]

def choicesEquiv (n q : ℕ) :
    ((Fin n → Fin (q+1)) × (Fin n → Bool)) ≃ (Fin n → LocalChoice q) where
  toFun p i := (p.1 i,p.2 i)
  invFun a := (fun i => (a i).1,fun i => (a i).2)
  left_inv p := rfl
  right_inv a := by
    funext i
    change ((a i).1,(a i).2)=a i
    exact Prod.eta _

/-- Actual oriented lower coordinate is exactly the local count
coordinate, for every count vector, by realizing the actual
Vandermonde permutation family. -/
theorem realized_lower_coordinate {n q : ℕ} (hq : 0<q)
    (k : Fin n → Fin (q+1)) (b : Fin n → Bool) (i : Fin n) :
    lowerCoordinate (actualFamily (realizeCount k)) (fun j => bitPerm (b j)) i=
      coordinate q (k i) (b i) := by
  unfold lowerCoordinate lowerInput
  change ((inputExponent (actualFamily (realizeCount k))
    (i,(bitPerm (b i)).symm false) : ℝ)-2*(q : ℝ)*(i.val : ℝ))/(q : ℝ)=_
  rw [bitPerm_symm_false,actualFamily_countInput,realizeCount_exact]
  have hk : (k i).val≤q := Nat.le_of_lt_succ (k i).isLt
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  cases h : b i <;>
    simp [coordinate,countInput,h,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk] <;>
    field_simp [hqR] <;> ring

noncomputable def commonFactor (k q : ℕ) : ℝ :=
  (physicalM (k+2) q+2)^(k+1)*(q : ℝ)^(k+1)

noncomputable def chainKernel (k q : ℕ) (a : Fin (k+2) → LocalChoice q) : ℝ :=
  ((q : ℝ)*coord q (a 0))*((q : ℝ)*coord q (a (Fin.last (k+1))))*
    ∏ i : Fin (k+1), (1+coord q (a (Fin.castSucc i))+coord q (a i.succ))

/-- Literal count-coordinate determinant equals orientation sign
times the full physical chain, with all common factors retained. -/
theorem countDet_chain (k q : ℕ) (hq : 0<q)
    (c : Fin (k+2) → Fin (q+1)) (b : Fin (k+2) → Bool) :
    (orientedMatrix (physicalM (k+2) q) (fun i => (countInput c i : ℝ))
       (fun j => bitPerm (b j))).det =
      (∏ j,if b j then (-1 : ℝ) else 1)*commonFactor k q*
        chainKernel k q (fun j => (c j,b j)) := by
  let π := actualFamily (realizeCount c)
  let o : Fin (k+2) → Equiv.Perm Bool := fun j => bitPerm (b j)
  have he (i : Fin (k+2) × Bool) : inputExponent π i=countInput c i := by
    unfold π
    rw [actualFamily_countInput,realizeCount_exact]
  have hp : pairPreserving π := actualFamily_pairPreserving _
  have hcoord (i : Fin (k+2)) : lowerCoordinate π o i=coordinate q (c i) (b i) :=
    realized_lower_coordinate hq c b i
  rw [orientedSlater_signed_product (k+2) (by omega)]
  simp only [Units.coe_prod,Int.cast_prod,bitPerm_sign]
  have hprod := all_groupFactors k q hq π hp o
  simp_rw [he,hcoord] at hprod
  change (∏ j,if b j then (-1 : ℝ) else 1)*
      (∏ g,groupFactor (show 0<k+2 by omega) (physicalM (k+2) q)
        (fun i => (countInput c i : ℝ)) o g)=_
  rw [hprod]
  unfold commonFactor chainKernel coord
  ring

end FQHEResearch.JainElectronicChoiceChain
