import FQHEResearch.ChargedB05Raise
import FQHEResearch.ChargedAllSlotAlternation

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function JainA05RankStability.Exterior

variable {q : ℕ}

theorem head_swap (p : ℕ) (r : Row) (T : Fin q → Row) {i j : Fin q} (h : i≠j) :
    localDet p (head r (T ∘ Equiv.swap i j)) = -localDet p (head r T) := by
  change detOn _ (chargedVandermonde^p) = _
  rw [head,chargedCons_swap_tail,detOn_perm]
  have h' : i.succ ≠ j.succ := by simpa using h
  rw [parity,Equiv.Perm.sign_swap h']
  simp
  rfl

theorem rho_swap (p : ℕ) (r : Row) (T : Fin q → Row) {i j : Fin q} (h : i≠j) :
    rho p r (T ∘ Equiv.swap i j) = -rho p r T := by
  rw [rho,rho,←Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  rw [←head_swap p _ _ h]
  congr 2
  simp [shift,update_comp_perm]

theorem theta_swap (p m : ℕ) (T : Fin q → Row) {i j : Fin q} (h : i≠j) :
    theta p m (T ∘ Equiv.swap i j) = -theta p m T := by
  rw [theta,theta,head_swap _ _ _ h,rho_swap _ _ _ h,smul_neg,neg_add]

theorem theta_duplicate (p m : ℕ) (T : Fin q → Row) {i j : Fin q}
    (h : i ≠ j) (he : T i = T j) : theta p m T = 0 := by
  have ht : T ∘ Equiv.swap i j = T := by
    funext k
    by_cases hi : k=i
    · subst k
      simp [he]
    by_cases hj : k=j
    · subst k
      simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hx := theta_swap p m T h
  rw [ht] at hx
  have hz : (2:ℂ) • theta p m T = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hx
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem z_smul (c : ℂ) (d : Row) : z (c • d) = c • z d := by
  apply Prod.ext <;> simp [z,JainA05RowProducts.rightMul,smul_add]

theorem tail_smul (p : ℕ) (r : Row) (T : Fin q → Row) (i : Fin q) (c : ℂ) (d : Row) :
    localDet p (head r (update T i (c • d))) = c • localDet p (head r (update T i d)) := by
  rw [←update_tail,localDet_smul,update_tail]

theorem rho_smul (p : ℕ) (r : Row) (T : Fin q → Row) (i : Fin q) (c : ℂ) (d : Row) :
    rho p r (update T i (c • d)) = c • rho p r (update T i d) := by
  rw [rho,rho,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp only [shift,update_self,z_smul,update_idem,tail_smul]
  · rw [shift_comm _ _ _ _ h,shift_comm _ _ _ _ h,tail_smul]

theorem theta_smul (p m : ℕ) (T : Fin q → Row) (i : Fin q) (c : ℂ) (d : Row) :
    theta p m (update T i (c • d)) = c • theta p m (update T i d) := by
  rw [theta,theta,tail_smul,rho_smul,smul_add,smul_comm (p:ℂ)]

end FQHEResearch.Exciton
