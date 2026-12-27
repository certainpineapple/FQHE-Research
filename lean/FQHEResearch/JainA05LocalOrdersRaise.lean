import FQHEResearch.JainA05RowSweep
import FQHEResearch.JainA02SingletRelative
import FQHEResearch.JainA02FluxOperators

/-! Paper I, §9. Infinitesimal common translation differentiates the
two coefficients of one row at a time. The Vandermonde is invariant. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalOrders
open JainA02RelativeIdeal JainA02GlobalRaise JainA02FluxOperators
open JainA02OperatorDeterminant JainA02OperatorDetCommutator JainA02SingletRelative
open JainA05LocalRows JainA05RowSweep

variable {q p : ℕ}

noncomputable def rowDeriv (R : Row) : Row := (R.1.derivative,R.2.derivative)

theorem raise_lift (i : Fin (q+1)) (A : Polynomial ℂ) :
    globalRaise (chargedLiftRow i A) = chargedLiftRow i A.derivative := by
  unfold globalRaise clusterRaise
  simp only [vectorField,pow_zero,one_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),chargedPartial_lift_same]
  exact fun j _ h => chargedPartial_lift_other j i h.symm A

theorem raise_localRow (R : Row) (i : Fin (q+1)) (f : P q) :
    globalRaise (localRow R i f) = localRow R i (globalRaise f) + localRow (rowDeriv R) i f := by
  simp only [localRow_apply,chargedRowAt,globalRaise_add,globalRaise_mul,raise_lift,
    globalRaise_partial,rowDeriv]
  ring

theorem raise_det (p : ℕ) (R : Fin (q+1) → Row) :
    globalRaise (localDet p R) = ∑ j, localDet p (Function.update R j (rowDeriv (R j))) := by
  let F (a i : Fin (q+1)) := localRow (R a) i
  let D (a i : Fin (q+1)) := localRow (rowDeriv (R a)) i
  let H : P q := chargedVandermonde ^ p
  let T : Op (P q) := raiseLinear Finset.univ
  have hc (a i) (f : P q) : T (F a i f) = F a i (T f) + D a i f := raise_localRow _ _ _
  have hz : T H = 0 := by
    apply globalRaise_pow_zero
    unfold chargedVandermonde
    apply globalRaise_prod_zero
    intro e _
    unfold chargedDifference
    rw [globalRaise_sub,globalRaise_X,globalRaise_X,sub_self]
  change T (operatorDet F (List.finRange (q+1)) H) = _
  rw [operatorDet_commutator T F D _ (List.nodup_finRange _) (by simp) hc, hz]
  have h0 : operatorDet F (List.finRange (q+1)) 0 = 0 := by
    unfold operatorDet signedSweep
    apply Finset.sum_eq_zero
    intro σ _
    have hs (l : List (Fin (q+1))) : sweep (fun i => F (σ i) i) l 0 = 0 := by
      induction l with | nil => rfl | cons i l ih => rw [sweep,ih,map_zero]
    rw [hs,smul_zero]
  rw [h0,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : Function.update F j (D j) =
      (fun a i => localRow (Function.update R j (rowDeriv (R j)) a) i) := by
    funext a i
    by_cases ha : a = j
    · subst a; simp [D]
    · rw [Function.update_of_ne ha, Function.update_of_ne ha]
  rw [he]
  rfl

theorem U_raise {f : P q} (hf : f ∈ U q p) : globalRaise f ∈ U q p := by
  have h : U q p ≤ (U q p).comap (raiseLinear Finset.univ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨R,rfl⟩
    change globalRaise (localDet p R) ∈ U q p
    rw [raise_det]
    exact Submodule.sum_mem _ fun _ _ => localDet_mem _ _
  exact h hf

end FQHEResearch.JainA05LocalOrders
