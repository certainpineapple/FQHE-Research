import FQHEResearch.ChargedB05Spinor
import FQHEResearch.ChargedB05Insertion

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial
open SingleQP hiding Row

variable {D m q p : ℕ} {r : Row}

/-- C.2 translated into coefficient bounds, with D=pq. -/
def InK (D m : ℕ) (r : Row) : Prop :=
  chargedCoeffBound (m+1) r.1 ∧ chargedCoeffBound (m+2) r.2 ∧
  r.1.coeff m = -((D:ℂ)+1) * r.2.coeff (m+1)

theorem InK.as_shell (hm : 1 ≤ m) (hr : InK D m r) :
    r ∈ chargedOriginalRowSpace (m-1) ((D+1:ℕ):ℂ) := by
  change chargedCoeffBound (m-1+2) r.1 ∧ chargedCoeffBound (m-1+3) r.2 ∧
    r.1.coeff (m-1+1) = -((D+1:ℕ):ℂ)*r.2.coeff (m-1+2)
  rw [show m-1+2=m+1 by omega,show m-1+3=m+2 by omega,
    Nat.sub_add_cancel hm,Nat.cast_add,Nat.cast_one]
  exact hr

theorem InK.low (hr : InK D m r) : r ∈ chargedOriginalRowSpace m (D:ℂ) := by
  refine ⟨fun i hi=>hr.1 i (by omega),fun i hi=>hr.2.1 i (by omega),?_⟩
  rw [hr.1 _ le_rfl,hr.2.1 _ le_rfl,mul_zero]

theorem next_shell (hr : r ∈ Shell p m q) : r ∈ Shell p (m+1) q := by
  refine ⟨fun i hi=>hr.1 i (by omega),fun i hi=>hr.2.1 i (by omega),?_⟩
  rw [hr.1 _ le_rfl,hr.2.1 _ le_rfl,mul_zero]

theorem InK.z_low (hr : InK D m r) : z r ∈ chargedOriginalRowSpace m (D:ℂ) := by
  have he : z r = (r.1*X+r.2,r.2*X) := by simp [z,JainA05RowProducts.rightMul]
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · omega
    · rw [coeff_add,coeff_mul_X,hr.1 i (by omega),hr.2.1 _ hi,add_zero]
  · rintro (_|i) hi
    · omega
    · rw [coeff_mul_X,hr.2.1 i (by omega)]
  · rw [coeff_add,coeff_mul_X,coeff_mul_X,hr.2.2]
    ring

theorem action_compose (r d : Row) (f : ℂ[X]) :
    action (compose r d) f = action (lift r) (action (lift d) f) := by
  simp only [action,chargedQPRowAction,lift,compose,zero_mul,add_zero,derivative_mul,map_add]
  ring

theorem action_S (D k : ℕ) :
    action (lift (S D)) (X^k) = C ((D:ℂ)-k)*X^(k+2) := by
  cases k with
  | zero => simp [action,chargedQPRowAction,lift,S]
  | succ k =>
    simp only [action,chargedQPRowAction,lift,S,derivative_X_pow,Nat.succ_sub_one,map_sub]
    simp only [pow_succ]
    ring

theorem InK.compose_valid (hm : 1 ≤ m) (hr : InK D m r) :
    Valid D m (compose r (S D)) := by
  intro k hk
  rw [action_compose,action_S,action_Cmul]
  by_cases h : k=D
  · simp [h]
  · apply le_trans (natDegree_C_mul_le _ _)
    exact le_trans ((low_physical (hr.as_shell hm)).valid (k+2) (by omega)) (by omega)

end FQHEResearch.Exciton
