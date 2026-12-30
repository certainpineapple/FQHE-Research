import FQHEResearch.ChargedB05Coherence
import FQHEResearch.JainA05RankStabilityDegree

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA05RankStability.Exterior Polynomial JainA02FluxOperators JainA02OriginalSinglet

variable {q J m : ℕ}

theorem grade_e (j : ℕ) : RowGrade (e j) (j+1) := by
  simp [RowGrade,e,coeff_X_pow]

theorem grade_b (D m : ℕ) : RowGrade (b D m) (m+3) := by
  refine ⟨?_,?_⟩
  · intro i hi
    by_contra h
    change (C (D:ℂ)*X^(m+2)).coeff i ≠ 0 at hi
    rw [coeff_C_mul,coeff_X_pow,if_neg (show i≠m+2 by omega),mul_zero] at hi
    exact hi rfl
  · simp [b,coeff_X_pow]

theorem grade_z {r : Row} {j : ℕ} (hr : RowGrade r j) :
    RowGrade (z r) (j+1) := by
  rw [show z r=(r.1*X+r.2,r.2*X) by simp [z,JainA05RowProducts.rightMul]]
  refine ⟨?_,?_⟩
  · intro i hi
    by_contra h
    have he : r.2.coeff i=0 := Classical.byContradiction fun he=>h (by have := hr.2 i he; omega)
    apply hi
    cases i with
    | zero => simp [he]
    | succ i =>
      have hf : r.1.coeff i=0 := Classical.byContradiction fun hf=>h (by have := hr.1 i hf; omega)
      simp [coeff_mul_X,hf,he]
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => exact congrArg Nat.succ (hr.2 i (by simpa [coeff_mul_X] using hi))

theorem twice_pairs (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  simpa [Nat.descFactorial,Nat.factorial,mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

private theorem weight_arith (p : ℕ) (w : ℕ)
    (hw : (q+1)*(m+2) = 2*w+J) :
    (((q+1)*(p*q+m):ℕ):ℂ) -
      2 * (((w + p*(q+1).choose 2 : ℕ):ℂ) - ((q+1 : ℕ):ℂ)) = (J:ℂ) := by
  have h : 2 * (q+1).choose 2 = (q+1)*q := twice_pairs (q+1)
  have hc := congrArg (Nat.cast : ℕ → ℂ) h
  have hd := congrArg (Nat.cast : ℕ → ℂ) hw
  push_cast at hc hd ⊢
  linear_combination hd - (p:ℂ) * hc

theorem det_weight (p : ℕ) (r : Row) (T : Fin q → Row) (j : ℕ) (w : Fin q → ℕ)
    (hr : RowGrade r j) (hT : ∀ i, RowGrade (T i) (w i))
    (hw : (q+1)*(m+2) = 2*(j+∑ i,w i)+J) :
    zLinear (p*q+m) Finset.univ (localDet p (head r T)) =
      (J:ℂ) • localDet p (head r T) := by
  let v : Fin (q+1) → ℕ := Fin.cons j w
  have hv (i) : RowGrade (head r T i) (v i) := by
    cases i using Fin.cases <;> simp [v,hr,hT]
  have hs : ∑ i,v i = j + ∑ i,w i := by simp [Fin.sum_univ_succ,v]
  let F := localDet p (head r T)
  change MvPolynomial.C (((Finset.univ : Finset (Fin (q+1))).card*(p*q+m):ℕ):ℂ)*F -
      MvPolynomial.C 2*globalEuler F = _
  unfold F
  rw [localDet_Euler p _ v hv,hs,Finset.card_univ,Fintype.card_fin,
    MvPolynomial.smul_eq_C_mul,←mul_assoc,←sub_mul,←map_mul,←map_sub,weight_arith p _ hw]

/-- C.6 expressed with twice the angular weight. The Jastrow degree
cancels exactly, leaving only the one-particle effective flux and
the shifted grades of the auxiliary rows. -/
theorem theta_weight (p : ℕ) (T : Fin q → Row) (w : Fin q → ℕ)
    (hT : ∀ i, RowGrade (T i) (w i))
    (hw : (q+1)*(m+2) = 2*(m+3+∑ i,w i)+J) :
    zLinear (p*q+m) Finset.univ (theta p m T) =
      (J:ℂ) • theta p m T := by
  rw [theta,map_add,map_smul,smul_add,smul_comm (J:ℂ) (p:ℂ),
    det_weight p _ _ _ w (grade_b _ _) hT hw,rho,map_sum,add_right_inj]
  apply congrArg ((p:ℂ) • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := fun j=>w j + if j=i then 1 else 0
  have hu (j) : RowGrade (shift T i j) (u j) := by
    by_cases h : j=i
    · subst j
      simpa [shift,u] using grade_z (hT i)
    · simpa [shift,u,h] using hT j
  apply det_weight _ _ _ _ u (grade_e (m+1)) hu
  have hs : ∑ j,u j = (∑ j,w j) + 1 := by simp [u,Finset.sum_add_distrib]
  rw [hs]
  omega

end FQHEResearch.Exciton
