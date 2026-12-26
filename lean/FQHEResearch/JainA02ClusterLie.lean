import FQHEResearch.JainA02RelativeIdeal
import FQHEResearch.ChargedRowOperatorCommutation

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02ClusterLie
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal

theorem partial_sum {N : ℕ} {I : Type*} (i : Fin (N+1))
    (T : Finset I) (f : I→P N) :
    chargedPartial i (∑ j∈T,f j)=∑ j∈T,chargedPartial i (f j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using chargedPartial_C i 0
  | @insert j T hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,chargedPartial_add,ih]

theorem vector_sum {N : ℕ} {I : Type*} (S : Finset (Fin (N+1))) (a : ℕ)
    (T : Finset I) (f : I→P N) :
    vectorField S a (∑ j∈T,f j)=∑ j∈T,vectorField S a (f j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [vector_zero]
  | @insert j T hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,vector_add,ih]

theorem vector_powX {N : ℕ} (S : Finset (Fin (N+1))) (a b : ℕ)
    (i : Fin (N+1)) (hi : i∈S) :
    vectorField S a ((X i : P N)^b)=X i^a*((b:P N)*X i^(b-1)) := by
  classical
  unfold vectorField
  simp only [chargedPartial_Xpow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [chargedPartial_Xpow,hj,Ne.symm hj]
  · exact fun h=>False.elim (h hi)

/-- Exact derivative of the cluster vector field, splitting
off the derivative of its polynomial coefficient. -/
theorem partial_vector {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ)
    (i : Fin (N+1)) (hi : i∈S) (f : P N) :
    chargedPartial i (vectorField S a f)=
      (a:P N)*X i^(a-1)*chargedPartial i f+vectorField S a (chargedPartial i f) := by
  classical
  unfold vectorField
  rw [partial_sum]
  simp only [chargedPartial_mul,Finset.sum_add_distrib,chargedPartial_commute i]
  congr 1
  simp only [chargedPartial_Xpow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [chargedPartial_Xpow,hj,Ne.symm hj]
  · exact fun h=>False.elim (h hi)

/-- Commutator of actual polynomial chart vector fields. No
formal sl2 representation or spin-sector identity is assumed. -/
theorem vector_commutator {N : ℕ} (S : Finset (Fin (N+1))) (a b : ℕ) (f : P N) :
    vectorField S a (vectorField S b f)-vectorField S b (vectorField S a f)=
      ∑ i∈S,(X i^a*((b:P N)*X i^(b-1))-X i^b*((a:P N)*X i^(a-1)))*chargedPartial i f := by
  classical
  -- Expand both double sums. The equal mixed derivative terms
  -- cancel after exchanging the i,j summation order.
  have he (u v : ℕ) :
      vectorField S u (vectorField S v f)=
        (∑ i∈S,X i^u*((v:P N)*X i^(v-1))*chargedPartial i f)+
        ∑ i∈S,∑ j∈S,X i^u*X j^v*chargedPartial i (chargedPartial j f) := by
    unfold vectorField
    simp only [partial_sum,chargedPartial_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp [chargedPartial_Xpow]
        ring
      · intro j _ hj
        simp [chargedPartial_Xpow,hj]
      · exact fun h=>False.elim (h hi)
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [he a b,he b a]
  have hc :
      (∑ i∈S,∑ j∈S,X i^a*X j^b*chargedPartial i (chargedPartial j f))=
      ∑ i∈S,∑ j∈S,X i^b*X j^a*chargedPartial i (chargedPartial j f) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [chargedPartial_commute j i]
    ring
  rw [hc]
  rw [show (∑ i∈S,X i^a*((b:P N)*X i^(b-1))*chargedPartial i f)+(∑ i∈S,∑ j∈S,X i^b*X j^a*chargedPartial i (chargedPartial j f))-(∑ i∈S,X i^b*((a:P N)*X i^(a-1))*chargedPartial i f+(∑ i∈S,∑ j∈S,X i^b*X j^a*chargedPartial i (chargedPartial j f))) = (∑ i∈S,X i^a*((b:P N)*X i^(b-1))*chargedPartial i f)-(∑ i∈S,X i^b*((a:P N)*X i^(a-1))*chargedPartial i f) by ring]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Chart raising and Euler commutator [V0,V1]=V0. -/
theorem raise_euler_commutator {N : ℕ} (S : Finset (Fin (N+1))) (f : P N) :
    vectorField S 0 (vectorField S 1 f)-vectorField S 1 (vectorField S 0 f)=vectorField S 0 f := by
  rw [vector_commutator]
  simp [vectorField]

/-- Chart raising and differential lowering [V0,V2]=2V1. -/
theorem raise_lowerpart_commutator {N : ℕ} (S : Finset (Fin (N+1))) (f : P N) :
    vectorField S 0 (vectorField S 2 f)-vectorField S 2 (vectorField S 0 f)=
      (2:P N)*vectorField S 1 f := by
  rw [vector_commutator]
  unfold vectorField
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp <;> ring

theorem euler_lowerpart_commutator {N : ℕ} (S : Finset (Fin (N+1))) (f : P N) :
    vectorField S 1 (vectorField S 2 f)-vectorField S 2 (vectorField S 1 f)=vectorField S 2 f := by
  rw [vector_commutator]
  unfold vectorField
  apply Finset.sum_congr rfl
  intro i _
  simp <;> ring

end FQHEResearch.JainA02ClusterLie
