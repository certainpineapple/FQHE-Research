import FQHEResearch.JainElectronicSignedCounts
import FQHEResearch.JainVandermondePairSum

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainElectronicBooleanFrame
open FQHEResearch.JainElectronicSignedCounts
open FQHEResearch.JainElectronicLocalChoices
open FQHEResearch.JainElectronicEnumeration
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainVandermondePairSum
open FQHEResearch.JainSlaterGroups

noncomputable def bitPerm (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else 1

theorem bitPerm_false (b : Bool) : bitPerm b false=b := by
  cases b <;> simp [bitPerm,Equiv.swap_apply_left]

theorem bitPerm_sign (b : Bool) : ((sign (bitPerm b) : ℤ) : ℝ)=
    if b then -1 else 1 := by
  cases b <;> simp [bitPerm,sign_swap Bool.false_ne_true]

/-- Transposed q-by-n Boolean assignments: the choices are grouped
by physical particle pair, then Vandermonde copy. -/
noncomputable def actualFamily {n q : ℕ} (u : Fin n → Fin q → Bool) :
    Fin q → Equiv.Perm (Fin n × Bool) :=
  fun f => prodCongrRight (fun j => bitPerm (u j f))

theorem actualFamily_pairPreserving {n q : ℕ} (u : Fin n → Fin q → Bool) :
    pairPreserving (actualFamily u) := by
  unfold pairPreserving
  intro f i b
  rfl

/-- No actual pair-preserving Vandermonde family is omitted and no
Boolean matrix is counted twice. -/
noncomputable def booleanFrameEquiv (n q : ℕ) :
    (Fin n → Fin q → Bool) ≃
      {π : Fin q → Equiv.Perm (Fin n × Bool) // pairPreserving π} := by
  classical
  let E := fun u : Fin n → Fin q → Bool =>
    (⟨actualFamily u,actualFamily_pairPreserving u⟩ :
      {π : Fin q → Equiv.Perm (Fin n × Bool) // pairPreserving π})
  refine Equiv.ofBijective E ⟨?_,?_⟩
  · intro u v h
    funext j f
    have he := congrArg Subtype.val h
    have hf := congrFun he f
    have hj := congrArg Prod.snd (congrArg
      (fun π : Equiv.Perm (Fin n × Bool) => π (j,false)) hf)
    change bitPerm (u j f) false=bitPerm (v j f) false at hj
    simpa only [bitPerm_false] using hj
  · intro π
    have hd (f : Fin q) : ∃ v : Fin n → Equiv.Perm Bool,
        π.val f=prodCongrRight v :=
      let ⟨v,h,_⟩ := pairPreserving_decomposition (π.val f) (π.prop f)
      ⟨v,h⟩
    choose v hv using hd
    let u : Fin n → Fin q → Bool := fun j f => (boolPermEquiv.symm (v f j))
    refine ⟨u,Subtype.ext ?_⟩
    funext f
    change actualFamily u f=π.val f
    rw [hv f]
    apply congrArg prodCongrRight
    funext j
    change bitPerm (boolPermEquiv.symm (v f j))=v f j
    have he (b : Bool) : bitPerm b=boolPermEquiv b := by cases b <;> rfl
    rw [he,Equiv.apply_symm_apply]

/-- The global sign of the actual family is the product of
the q-copy Boolean signs grouped by pair. -/
theorem actualFamily_sign {n q : ℕ} (u : Fin n → Fin q → Bool) :
    vandermondeSign (actualFamily u)=∏ j,boolSign (u j) := by
  unfold vandermondeSign boolSign actualFamily
  simp only [sign_prodCongrRight,Units.coe_prod,Int.cast_prod,bitPerm_sign]
  exact Finset.prod_comm

theorem trueSet_count_sum {q : ℕ} (f : Fin q → Bool) :
    count f=∑ i,if f i then 1 else 0 := by
  unfold count trueSet
  rw [Finset.card_filter]

/-- The actual residual q-copy count is exactly the Boolean
count used in the already proved signed zero/one aggregation. -/
theorem actualFamily_swapCount {n q : ℕ} (u : Fin n → Fin q → Bool) (i : Fin n) :
    swapCount (actualFamily u) i=count (u i) := by
  rw [trueSet_count_sum]
  unfold swapCount
  apply Finset.sum_congr rfl
  intro f _
  change (if bitPerm (u i f) false then 1 else 0)=_
  rw [bitPerm_false]

end FQHEResearch.JainElectronicBooleanFrame
