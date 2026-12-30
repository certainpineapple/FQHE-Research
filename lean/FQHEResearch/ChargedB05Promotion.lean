import FQHEResearch.ChargedB05Boundary

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial
open SingleQP hiding Row

variable {D m q p : ℕ} {r : Row}

noncomputable def e (j : ℕ) : Row := (X^j,0)
noncomputable def a (m : ℕ) := e (m+1)
noncomputable def b (D m : ℕ) : Row := (C (D:ℂ)*X^(m+2),-X^(m+3))

theorem e_low (D : ℕ) {j : ℕ} (hj : j ≤ m) : e j ∈ chargedOriginalRowSpace m (D:ℂ) := by
  refine ⟨fun i hi=>?_,fun i _=>by simp [e],?_⟩
  · simp [e,coeff_X_pow,show i≠j by omega]
  · simp [e,coeff_X_pow,show m+1≠j by omega]

theorem b_high (D m : ℕ) : b D m ∈ chargedOriginalRowSpace (m+1) (D:ℂ) := by
  refine ⟨fun i hi=>?_,fun i hi=>?_,?_⟩
  · simp [b,coeff_C_mul,coeff_X_pow,show i≠m+2 by omega]
  · simp [b,coeff_X_pow,show i≠m+3 by omega]
  · simp [b,coeff_C_mul,coeff_X_pow,Nat.add_assoc]

theorem z_e (m : ℕ) : z (e m) = a m := by
  simp [z,JainA05RowProducts.rightMul,e,a,pow_succ]

theorem compose_e (D m : ℕ) : compose (e m) (S D) = lift (b D m) := by
  simp only [compose,e,S,lift,b,pow_succ,zero_mul,add_zero]
  congr 1
  · ring
  · congr 1
    ring

/-- B.12, extended linearly in the second-level coefficient.
Every e_j maps to zero and U_s maps to V_(s+3). -/
noncomputable def promote (D m : ℕ) (r : Row) := third D m (X^3*r.2)

theorem promote_e (D m j : ℕ) : promote D m (e j) = 0 := by
  simp [promote,third,e]

theorem InK.promote_physical (hr : InK D m r) : Physical D m (promote D m r) := by
  apply third_physical
  apply le_trans natDegree_mul_le
  rw [natDegree_X_pow]
  have := (chargedQP_degree_iff_coeff (m+1) r.2).2 hr.2.1
  omega

noncomputable def corrected (D m : ℕ) (r : Row) : Row :=
  let t := compose r (S D) + promote D m r
  (t.1,t.2.1)

/-- B.14: cancellation takes place in the actual second-order operator,
not just after evaluating the determinant. -/
theorem corrected_eq (D m : ℕ) (r : Row) :
    lift (corrected D m r) = compose r (S D) + promote D m r := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (0 : ℂ[X]) = r.2 * -X^3 + X^3 * r.2
  ring

theorem InK.corrected_low (hD : 1 ≤ D) (hm : 1 ≤ m) (hr : InK D m r) :
    corrected D m r ∈ chargedOriginalRowSpace m (D:ℂ) := by
  apply low_bounds hD
  change Valid D m (lift _)
  rw [corrected_eq]
  intro k hk
  have hadd (u v : SingleQP.Row) :
      action (u+v) (X^k) = action u (X^k) + action v (X^k) := by
    simp only [action,chargedQPRowAction,Prod.fst_add,Prod.snd_add]
    ring
  rw [hadd]
  exact le_trans (natDegree_add_le _ _) (max_le (hr.compose_valid hm k hk)
    (hr.promote_physical.valid k hk))

end FQHEResearch.Exciton
