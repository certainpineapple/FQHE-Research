import FQHEResearch.JainElectronicCountRegroup
import FQHEResearch.JainSlaterWeightedSum

open scoped BigOperators
namespace FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainPairPrefix
open FQHEResearch.JainSlaterWeightedSum

noncomputable def coordinate (q : ℕ) (k : Fin (q+1)) (b : Bool) : ℝ :=
  if b then 1-(k.val : ℝ)/(q : ℝ) else (k.val : ℝ)/(q : ℝ)

/-- Exact matching support from JainElectronicLocalChoices.
False word letter is R, true is S_q, not fixed-target S_2. -/
def allowed (q : ℕ) (s : Bool) (k : Fin (q+1)) (b : Bool) : Prop :=
  if s then (b=false ∧ k.val=1)∨(b=true ∧ k.val=0)
  else b=false ∧ k.val=0

instance (q : ℕ) (s : Bool) (k : Fin (q+1)) (b : Bool) :
    Decidable (allowed q s k b) := by unfold allowed; infer_instance

noncomputable def localAggregate (q : ℕ) (s : Bool) (F : ℝ → ℝ) : ℝ :=
  ∑ k : Fin (q+1), ∑ b : Bool, if allowed q s k b then
    signedCountWeight q k*(if b then (-1 : ℝ) else 1)*F (coordinate q k b) else 0

theorem localAggregate_R (q : ℕ) (F : ℝ → ℝ) :
    localAggregate q false F=F 0 := by
  classical
  unfold localAggregate
  simp only [Fintype.sum_bool]
  simp only [allowed, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true,
    if_false,if_true,false_and,true_and,zero_add]
  rw [Finset.sum_eq_single (0 : Fin (q+1))]
  · simp [coordinate,signedCountWeight_zero]
  · intro k _ hk
    have hk' : k.val≠0 := fun h => hk (Fin.ext h)
    simp [hk']
  · simp

theorem localAggregate_S (q : ℕ) (hq : 0<q) (F : ℝ → ℝ) :
    localAggregate q true F=-(q : ℝ)*F (1/(q : ℝ))-F 1 := by
  classical
  unfold localAggregate
  simp only [Fintype.sum_bool]
  simp only [allowed,Bool.false_eq_true,Bool.true_eq_false,eq_self_iff_true,
    if_false,if_true,false_and,true_and,false_or,or_false]
  rw [Finset.sum_add_distrib]
  have h0 : (∑ k : Fin (q+1),if k.val=0 then
      signedCountWeight q k*(-1)*F (coordinate q k true) else 0) = -F 1 := by
    rw [Finset.sum_eq_single (0 : Fin (q+1))]
    · simp [coordinate,signedCountWeight_zero]
    · intro k _ hk
      exact if_neg (fun h => hk (Fin.ext h))
    · simp
  have h1 : (∑ k : Fin (q+1),if k.val=1 then
      signedCountWeight q k*1*F (coordinate q k false) else 0) =
      -(q : ℝ)*F (1/(q : ℝ)) := by
    rw [Finset.sum_eq_single (⟨1,by omega⟩ : Fin (q+1))]
    · simp [coordinate,signedCountWeight_one q hq]
    · intro k _ hk
      exact if_neg (fun h => hk (Fin.ext h))
    · simp
  rw [h0,h1]
  ring

/-- This is the direct local link between actual signed count
enumeration and the accepted polynomial coefficient operation. -/
theorem localAggregate_marked (q : ℕ) (hq : 0<q) (s : Bool) (F : ℝ → ℝ) :
    localAggregate q s F=(markedPairBlock q F).coeff (if s then 1 else 0) := by
  cases s
  · simpa only [Bool.false_eq_true,if_false,markedPairBlock_R] using localAggregate_R q F
  · simpa only [if_true,eq_self_iff_true,markedPairBlock_S q hq] using localAggregate_S q hq F

/-- Both actual endpoint rows have derivative weight q*u and the
same S-type support, with ordinary coordinate t=q*(1-u). This
derives the -q weights at t=q-1 and t=0 directly, rather than
assuming endpoint reflection. -/
theorem endpointAggregate (q : ℕ) (hq : 0<q) (F : ℝ → ℝ) :
    localAggregate q true (fun u => (q : ℝ)*u*F ((q : ℝ)*(1-u))) =
      endpointWeight q F := by
  rw [localAggregate_S q hq]
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have he : (q : ℝ)*(1/(q : ℝ))=1 := by field_simp [hqR]
  have ht : (q : ℝ)*(1-1/(q : ℝ))=(q : ℝ)-1 := by
    rw [mul_sub,mul_one,he]
  rw [he,ht]
  simp [endpointWeight,pairKernel_coeff_one,pairKernel_coeff_zero] <;> ring

end FQHEResearch.JainElectronicLocalAggregation
