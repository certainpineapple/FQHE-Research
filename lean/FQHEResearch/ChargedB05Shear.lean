import FQHEResearch.ChargedB05Flux

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function
open SingleQP hiding Row

variable {p m q : ℕ}

private theorem shift_lift (s : ℕ) (r : Row) (c : ℂ) :
    lift (r + c • e s) = lift r + c • lift (e s) := by
  simp [lift]

private theorem shift_promote (p m s : ℕ) (r : Row) (c : ℂ) :
    promote p m (r + c • e s) = promote p m r := by simp [promote,e]

private theorem off_diagonal (p m : ℕ) (R : Fin (q+1) → Row) (i j : Fin (q+1))
    (h : i≠j) (r : Row) :
    replaceRow (lift ∘ update R j r) i (chargedVandermonde^p)
      (promote (p*q) m (update R j r i)) =
    replaceRow (promoted p m R i) j (chargedVandermonde^p) (lift r) := by
  simp only [replaceRow,LinearMap.coe_mk,AddHom.coe_mk,promoted]
  rw [update_of_ne h,←update_post,show update
    (update (lift ∘ R) j (lift r)) i (promote (p*q) m (R i)) =
    update (update (lift ∘ R) i (promote (p*q) m (R i))) j (lift r)
      by rw [update_comm h]]

/-- Superposition before coherent promotion. The changed row itself
has unchanged principal coefficient, so its promoted term cancels
out of the difference. -/
theorem coherent_shift (p m s : ℕ) (R : Fin (q+1) → Row) (j : Fin (q+1))
    (r : Row) (c : ℂ) :
    coherent p m (update R j (r + c • e s)) = coherent p m (update R j r) +
      c • coherent p m (update R j (e s)) := by
  unfold coherent
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=j
  · subst i
    simp only [update_self,shift_promote,promote_e,map_zero,smul_zero,add_zero,
      replaceRow,LinearMap.coe_mk,AddHom.coe_mk,←update_post,update_idem]
  · simp only [off_diagonal p m R i j h,shift_lift,map_add,map_smul]

theorem coherent_e_duplicate (p m s : ℕ) (R : Fin (q+1) → Row) {i j : Fin (q+1)}
    (hne : i≠j) (hi : R i=e s) (hj : R j=e s) : coherent p m R = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k=i
  · rw [h,hi,promote_e,map_zero]
  by_cases g : k=j
  · rw [g,hj,promote_e,map_zero]
  apply alt_duplicate _ _ hne
  rw [update_of_ne (Ne.symm h),update_of_ne (Ne.symm g),comp_apply,comp_apply,hi,hj]

theorem coherent_shear (p m s : ℕ) (R : Fin (q+1) → Row) {i j : Fin (q+1)}
    (hne : i≠j) (hi : R i=e s) (r : Row) (c : ℂ) :
    coherent p m (update R j (r + c • e s)) = coherent p m (update R j r) := by
  have h := coherent_e_duplicate p m s (update R j (e s)) hne
    (by rw [update_of_ne hne,hi]) (update_self _ _ _)
  rw [coherent_shift,h,smul_zero,add_zero]

end FQHEResearch.Exciton
