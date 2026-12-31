import FQHEResearch.JainJK02MatchingRegular
import FQHEResearch.JainJK02DeterminantRead
import FQHEResearch.JainJK02FirstOrderRead

open scoped BigOperators
namespace FQHEResearch.JainJK01Columns
open MvPolynomial Polynomial Matrix
open JainA02RelativeIdeal JainA02Eq14Factors JainA02PhysicalDelta
open JainJK02MatchingDeterminant JainJK02MatchingSets JainJK02MatchingExponent
open JainJK02CanonicalMatchings JainJK02LiteralColumns JainJK02VandermondeRead
open JainJK02DeterminantRead JainJK02FirstOrderRead
open JainA02ActualSingletRows JainA02OperatorDeterminant JainJK02FullRowRebase JainOrderedParticle

variable {N t : ℕ}

/-- The literal single-column J_i from the manuscript, with actual
labelled polynomial differences and no cross-column derivatives. -/
noncomputable def columnJ (i : Fin (N+1)) : P N :=
  ∏ j∈(Finset.univ : Finset (Fin (N+1))).erase i,(X j-X i)

private theorem column_product_derivative (z : Fin (N+1)→ℂ) (hz : Function.Injective z)
    (i : Fin (N+1)) (S : Finset (Fin (N+1))) (hi : i∉S) :
    MvPolynomial.eval z (chargedPartial i (∏ j∈S,(X j-X i : P N)))=
      (∏ j∈S,(z j-z i))*(∑ j∈S,(z i-z j)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : chargedPartial i (1:P N)=0 := by simpa using chargedPartial_C i (1:ℂ)
    simp [h0]
  | @insert j S hj ih =>
    have hne : i≠j := fun h=>hi (h ▸ Finset.mem_insert_self _ _)
    have hiS : i∉S := fun h=>hi (Finset.mem_insert_of_mem h)
    have hd : chargedPartial i (X j-X i : P N)=-1 := by
      rw [partial_sub,chargedPartial_X,chargedPartial_X]
      simp [Pi.single_apply,hne,Ne.symm hne]
    have hδ : z i-z j≠0 := sub_ne_zero.mpr (hz.ne hne)
    rw [Finset.prod_insert hj,Finset.sum_insert hj,chargedPartial_mul,hd]
    simp only [map_add,map_mul,map_neg,map_one,map_sub,MvPolynomial.eval_X,ih hiS,map_prod]
    have hsign : (z j-z i)*(z i-z j)⁻¹=(-1:ℂ) := by
      rw [show z j-z i=-(z i-z j) by ring,neg_mul, mul_inv_cancel₀ hδ]
    calc
      _=(z j-z i)*(∏ j∈S,(z j-z i))*(∑ j∈S,(z i-z j)⁻¹)-
          (∏ j∈S,(z j-z i)) := by ring
      _=((z j-z i)*(∏ j∈S,(z j-z i)))*((z i-z j)⁻¹+∑ j∈S,(z i-z j)⁻¹) := by
        rw [mul_add,show (z j-z i)*(∏ j∈S,(z j-z i))*(z i-z j)⁻¹=
          ((z j-z i)*(z i-z j)⁻¹)*(∏ j∈S,(z j-z i)) by ring,hsign]
        ring
      _ = _ := by rw [Finset.prod_insert hj]

theorem columnJ_derivative_eval (z : Fin (N+1)→ℂ) (hz : Function.Injective z)
    (i : Fin (N+1)) (r : ℕ) :
    MvPolynomial.eval z (chargedPartial i ((columnJ i)^r))=
      (r:ℂ)*(MvPolynomial.eval z (columnJ i))^r*fieldS z i := by
  have hJ : MvPolynomial.eval z (chargedPartial i (columnJ i))=
      MvPolynomial.eval z (columnJ i)*fieldS z i := by
    unfold columnJ fieldS
    rw [column_product_derivative z hz i _ (by simp)]
    simp [map_prod]
  induction r with
  | zero =>
    have h0 : chargedPartial i (1:P N)=0 := by simpa using chargedPartial_C i (1:ℂ)
    simp [h0]
  | succ r ih =>
    rw [pow_succ,chargedPartial_mul,map_add,map_mul,map_mul,ih,hJ,map_pow,Nat.cast_succ]
    ring

theorem normalized_column_j_eval (z : Fin (2*t+2)→ℂ) (hz : Function.Injective z)
    (q : ℕ) (hq : 0<q) (r c : Row t) :
    MvPolynomial.eval z (normalizedOperator q r c ((columnJ (particleIndex c))^q))=
      matchingMatrix z ∅ r c * (MvPolynomial.eval z (columnJ (particleIndex c)))^q := by
  unfold normalizedOperator
  rw [rebased_row_literal q hq]
  unfold chargedRowAt
  rw [map_add,map_mul,map_mul,eval_lift,eval_lift,map_pow,columnJ_derivative_eval z hz]
  rw [derivativeCol_eq]
  simp only [MvPolynomial.eval_mul,MvPolynomial.eval_C,matchingMatrix,endpointExp,Finset.sum_empty,Finsupp.zero_apply,
    Nat.zero_ne_one,if_false]
  have hq' : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  field_simp
  ring

theorem matching_empty_general (z : Fin (2*t+2)→ℂ) :
    matchingSum (t:=t) 0 z=(matchingMatrix (t:=t) z ∅).det := by
  classical
  unfold matchingSum
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · simp [disjointEndpoints]
  · intro T hT hn
    have hc : T.card≠0 := fun h=>hn (Finset.card_eq_zero.mp h)
    by_cases h : disjointEndpoints T
    · rw [if_pos h,zero_pow hc,zero_mul,zero_mul]
    · rw [if_neg h]

end FQHEResearch.JainJK01Columns
