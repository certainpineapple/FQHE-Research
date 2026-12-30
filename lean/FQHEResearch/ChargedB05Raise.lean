import FQHEResearch.JainA05RankStabilityMultilinear
import FQHEResearch.ChargedB05Coherence
import FQHEResearch.JainA05LocalOrdersRaise

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA05LocalOrders JainA02GlobalRaise Function JainA05RankStability.Exterior

variable {q : ℕ}

theorem localDet_add (p : ℕ) (R : Fin (q+1) → Row) (i : Fin (q+1)) (r d : Row) :
    localDet p (update R i (r+d)) =
      localDet p (update R i r) + localDet p (update R i d) := by
  have h := (detRows ((chargedVandermonde : P q)^p)).map_update_add R i r d
  simp only [detRows_apply] at h
  exact h

theorem localDet_smul (p : ℕ) (R : Fin (q+1) → Row) (i : Fin (q+1)) (c : ℂ) (r : Row) :
    localDet p (update R i (c • r)) = c • localDet p (update R i r) := by
  have h := (detRows ((chargedVandermonde : P q)^p)).map_update_smul R i c r
  simp only [detRows_apply] at h
  exact h

theorem tail_add (p : ℕ) (r : Row) (T : Fin q → Row) (i : Fin q) (d f : Row) :
    localDet p (head r (update T i (d+f))) =
      localDet p (head r (update T i d)) + localDet p (head r (update T i f)) := by
  rw [←update_tail,localDet_add,update_tail,update_tail]

theorem raise_head (p : ℕ) (r : Row) (T : Fin q → Row) :
    globalRaise (localDet p (head r T)) =
      localDet p (head (rowDeriv r) T) +
      ∑ i,localDet p (head r (update T i (rowDeriv (T i)))) := by
  rw [raise_det,Fin.sum_univ_succ]
  simp only [head_zero,head_succ,update_head,update_tail]

theorem rowDeriv_z (r : Row) : rowDeriv (z r) = z (rowDeriv r) + r := by
  apply Prod.ext <;>
    simp [rowDeriv,z,JainA05RowProducts.rightMul,Polynomial.derivative_mul]
  ring

theorem shift_comm (T : Fin q → Row) (i j : Fin q) (d : Row) (h : i ≠ j) :
    shift (update T j d) i = update (shift T i) j d := by
  rw [shift,update_of_ne h,shift,update_comm h]

private theorem shift_term (p : ℕ) (r : Row) (T : Fin q → Row) (i j : Fin q) :
    localDet p (head r (update (shift T i) j (rowDeriv (shift T i j)))) =
      localDet p (head r (shift (update T j (rowDeriv (T j))) i)) +
      if i=j then localDet p (head r T) else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    simp only [shift,update_self,update_idem,rowDeriv_z,tail_add,update_eq_self]
  · rw [if_neg h,add_zero,shift_comm _ _ _ _ h,
      show shift T i j=T j from update_of_ne (Ne.symm h) _ _]

/-- C.5. Differentiation of the right multiplier gives one
undifferentiated determinant for each auxiliary particle. -/
theorem raise_rho (p : ℕ) (r : Row) (T : Fin q → Row) :
    globalRaise (rho p r T) =
      rho p (rowDeriv r) T + (∑ i,rho p r (update T i (rowDeriv (T i)))) +
        (q:ℂ) • localDet p (head r T) := by
  rw [rho,globalRaise_sum]
  simp only [raise_head,shift_term,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,MvPolynomial.smul_eq_C_mul,map_natCast,rho,add_assoc]
  apply congrArg (_ + ·)
  apply congrArg (· + _)
  rw [Finset.sum_comm]

end FQHEResearch.Exciton
