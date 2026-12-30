import FQHEResearch.ChargedB05Raise

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA05LocalOrders JainA02GlobalRaise Function Polynomial

variable {p m q : ℕ}

theorem rowDeriv_a (m : ℕ) :
    rowDeriv (a m) = (((m+1:ℕ):ℂ)) • e m := by
  simp [a,e,rowDeriv,derivative_X_pow,Polynomial.smul_eq_C_mul]

theorem rowDeriv_b (D m : ℕ) :
    rowDeriv (b D m) + (D:ℂ) • a m =
      (((m+3:ℕ):ℂ)) • (C (D:ℂ)*X^(m+1),-X^(m+2)) := by
  apply Prod.ext <;>
    simp only [b,a,e,rowDeriv,derivative_X_pow,derivative_C_mul,map_neg,Nat.succ_sub_one,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Polynomial.smul_eq_C_mul,zero_mul,mul_zero,add_zero] <;>
    simp only [Nat.cast_add,map_add,map_natCast,map_ofNat,zero_mul,mul_zero,add_zero] <;> ring

theorem rowDeriv_a_low (p m q : ℕ) : rowDeriv (a m) ∈ Shell p m q := by
  rw [rowDeriv_a]
  exact Submodule.smul_mem _ _ (e_low _ le_rfl)

theorem rowDeriv_b_low (p m q : ℕ) :
    rowDeriv (b (p*q) m) + ((p*q:ℕ):ℂ) • a m ∈ Shell p m q := by
  rw [rowDeriv_b]
  apply Submodule.smul_mem
  refine ⟨fun i hi=>?_,fun i hi=>?_,?_⟩
  · dsimp only
    rw [coeff_C_mul,coeff_X_pow,if_neg (show i≠m+1 by omega),mul_zero]
  · simp [coeff_X_pow,show i≠m+2 by omega]
  · dsimp only
    rw [coeff_C_mul]
    simp

theorem localDet_head (p : ℕ) (r d : Row) (c : ℂ) (T : Fin q → Row) :
    localDet p (head (r+c • d) T) =
      localDet p (head r T) + c • localDet p (head d T) := by
  have h := localDet_add p (head r T) 0 r (c • d)
  rwa [localDet_smul,update_head,update_head,update_head] at h

/-- C.5 without taking a quotient. The two correction terms
have ordinary shell rows by the preceding boundary calculations. -/
theorem raise_theta (p m : ℕ) (T : Fin q → Row) :
    globalRaise (theta p m T) =
      localDet p (head (rowDeriv (b (p*q) m) + ((p*q:ℕ):ℂ) • a m) T)
      + (p:ℂ) • rho p (rowDeriv (a m)) T +
      ∑ j,theta p m (update T j (rowDeriv (T j))) := by
  have hs (c : ℂ) (f : P q) : globalRaise (c • f) = c • globalRaise f := by
    rw [MvPolynomial.smul_eq_C_mul,globalRaise_C_mul,MvPolynomial.smul_eq_C_mul]
  rw [theta,globalRaise_add,hs,raise_head,raise_rho,localDet_head]
  simp only [theta,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,Nat.cast_mul]
  abel

theorem raise_theta_mod (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (T : Fin q → Row) (ht : ∀ i, InK (p*q) m (T i)) :
    globalRaise (theta p m T) - ∑ j,theta p m (update T j (rowDeriv (T j))) ∈
      ordinary p m q := by
  rw [raise_theta,add_sub_cancel_right]
  apply Submodule.add_mem
  · exact ordinary_mem hp hm _ (head_low (rowDeriv_b_low _ _ _) (fun i=>(ht i).low))
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact ordinary_mem hp hm _ (head_low (rowDeriv_a_low _ _ _)
      (update_low _ (fun j=>(ht j).low) (ht i).z_low))

end FQHEResearch.Exciton
