import FQHEResearch.JainA02ActualSingletRows

open MvPolynomial
open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainA02ActualSingletLink
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA02ActualSingletRows
open FQHEResearch.JainActualPartial
open FQHEResearch.JainActualDifferentialProjection
open FQHEResearch.JainAllRowSweep
open FQHEResearch.JainRowDerivativeLoss
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainA02HighestWeightDegree

theorem physicalRow_independent_mul {t : ℕ} (M : ℂ) (r c : Row t) (G F : P (2*t+1))
    (hG : chargedPartial (particleIndex c) G=0) :
    physicalRow M r c (G*F)=G*physicalRow M r c F := by
  have hB (j : ℕ) : rowB (particleIndex c) j (G*F)=G*rowB (particleIndex c) j F := by
    unfold rowB
    rw [show (X (particleIndex c):P (2*t+1))^j*(G*F)=G*((X (particleIndex c):P (2*t+1))^j*F) by ring,
      chargedPartial_mul,hG,zero_mul,zero_add]
  rcases r with ⟨j,b⟩
  cases b
  · exact hB _
  · change rowA _ M _ _=G*rowA _ M _ _
    unfold rowA
    rw [hB]
    ring

noncomputable def listProduct {t : ℕ} (l : List (Row t)) : P (2*t+1) :=
  (l.map (fun i=>(X (particleIndex i):P (2*t+1)))).prod

theorem listProduct_independent {t : ℕ} (l : List (Row t)) (c : Row t) (hc : c∉l) :
    chargedPartial (particleIndex c) (listProduct l)=0 := by
  induction l with
  | nil=>simpa [listProduct] using chargedPartial_C (particleIndex c) 1
  | cons i l ih=>
    have hi : i≠c:=fun h=>hc (by simp [h])
    have hl : c∉l:=fun h=>hc (by simp [h])
    have he : particleIndex i≠particleIndex c:=(particleEquiv (t+1)).injective.ne hi
    simp only [listProduct,List.map_cons,List.prod_cons,chargedPartial_mul,chargedPartial_X,if_neg he]
    change 0*listProduct l+(X (particleIndex i):P (2*t+1))*chargedPartial (particleIndex c) (listProduct l)=0
    rw [ih hl,zero_mul,mul_zero,add_zero]

theorem shifted_transport {t : ℕ} (M : ℂ) (r c : Row t) (f : CPoly (t+1)) :
    particleComplexEquiv t (shiftedRowOp (partialAt t) M r.1.val r.2 c f)=
      (X (particleIndex c):P (2*t+1))*physicalRow M r c (particleComplexEquiv t f) := by
  have he : particleComplexEquiv t (X c)=(X (particleIndex c):P (2*t+1)):=by
    simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply,particleEquiv] <;> rfl
  have hd : particleComplexEquiv t (partialAt t c f)=chargedPartial (particleIndex c) (particleComplexEquiv t f):=by simp [partialAt]
  have hC (a : ℂ) : particleComplexEquiv t (C a)=C a := (particleComplexEquiv t).commutes a
  have hT : particleComplexEquiv t (shiftedRowOp (partialAt t) M r.1.val r.2 c f)=
      shiftedRowOp (@chargedPartial (2*t+1)) M r.1.val r.2 (particleIndex c) (particleComplexEquiv t f) := by
    unfold shiftedRowOp
    split_ifs <;> simp only [map_mul,map_add,map_sub,map_pow,hC,he,hd]
  rw [hT,shifted_row_eq_unshifted] <;> rfl

theorem full_shifted_sweep {t : ℕ} (M : ℂ) (σ : Equiv.Perm (Row t))
    (l : List (Row t)) (hn : l.Nodup) (f : CPoly (t+1)) :
    particleComplexEquiv t (rowSweep (partialAt t) M (physicalRowData σ) l f)=
      listProduct l*sweep (fun i=>physicalRow M (σ i) i) l (particleComplexEquiv t f) := by
  induction l with
  | nil=>simp [rowSweep,listProduct,sweep]
  | cons i l ih=>
    have hi : i∉l:=(List.nodup_cons.mp hn).1
    have hl : l.Nodup:=(List.nodup_cons.mp hn).2
    rw [rowSweep]
    change particleComplexEquiv t (shiftedRowOp (partialAt t) M (σ i).1.val (σ i).2 i
      (rowSweep (partialAt t) M (physicalRowData σ) l f))=_
    rw [shifted_transport,ih hl,physicalRow_independent_mul _ _ _ _ _ (listProduct_independent l i hi)]
    change (X (particleIndex i):P (2*t+1))*(listProduct l*physicalRow M (σ i) i
      (sweep (fun j=>physicalRow M (σ j) j) l (particleComplexEquiv t f)))=
      ((X (particleIndex i):P (2*t+1))*listProduct l)*physicalRow M (σ i) i
        (sweep (fun j=>physicalRow M (σ j) j) l (particleComplexEquiv t f))
    ring

theorem listProduct_full {t : ℕ} :
    listProduct (fullList (t+1))=
      particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (particleMonomial (t+1))) := by
  classical
  unfold listProduct
  rw [← List.prod_toFinset _ (fullList_nodup (t+1))]
  simp only [fullList,Finset.toList_toFinset]
  have h : MvPolynomial.map Complex.ofRealHom (particleMonomial (t+1))=
      ∏ i : Row t,(X i:CPoly (t+1)) := by
    unfold particleMonomial
    rw [MvPolynomial.map_monomial,map_one]
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
    · have he (i : Row t) : exponentVector (fun _ : Row t=>1) i=1 := by
        unfold exponentVector
        simpa only [Finsupp.equivFunOnFinite_apply] using
          (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Row t=>1)) i)
      simp [he]
    · simp
  rw [h,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply,particleEquiv] <;> rfl

theorem actual_unshifted_operatorDet (t q : ℕ) (M : ℝ) :
    particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))=
      operatorDet (physicalRow (M:ℂ)) (fullList (t+1))
        ((particleComplexEquiv t (orderedVanderR (R:=ℂ) (t+1)))^q) := by
  classical
  let F := particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (particleMonomial (t+1)))
  have hF : F≠0:=by
    unfold F
    rw [← listProduct_full]
    unfold listProduct
    apply List.prod_ne_zero
    intro ha
    obtain ⟨i,_,he⟩ := List.mem_map.mp ha
    exact MvPolynomial.X_ne_zero _ he
  letI : NoZeroDivisors (P (2*t+1)):=FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  apply mul_left_cancel₀ hF
  have hs := congrArg (particleComplexEquiv t) (differentialProjection_eq t q M)
  rw [shifted_eq_particleMonomial_mul,map_mul,map_mul] at hs
  rw [← hs]
  unfold differentialProjection operatorDet signedSweep
  simp only [map_sum,map_mul,map_pow,AlgEquiv.commutes]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [full_shifted_sweep _ _ _ (fullList_nodup _),listProduct_full,map_pow]
  have hc : particleComplexEquiv t (C ((sign σ:ℤ):ℂ))=C ((sign σ:ℤ):ℂ) :=
    (particleComplexEquiv t).commutes _
  rw [hc]
  simp only [Algebra.smul_def]
  change C ((sign σ:ℤ):ℂ)*(F*sweep _ _ _) = F*(C ((sign σ:ℤ):ℂ)*sweep _ _ _)
  exact mul_left_comm _ _ _

end FQHEResearch.JainA02ActualSingletLink
