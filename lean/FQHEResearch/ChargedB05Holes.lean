import FQHEResearch.ChargedB05Chains
import FQHEResearch.ChargedB05Alternation

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function JainA05LocalOrders JainA02GlobalRaise JainA02FluxOperators

variable {p m q u v : ℕ}

theorem chain_closed (c : ℂ) (t : Fin u ⊕ Fin v) :
    rowDeriv (chain c t) = 0 ∨
      ∃ j : Fin u ⊕ Fin v, j ≠ t ∧ ∃ d : ℂ, rowDeriv (chain c t) = d • chain c j := by
  cases t with
  | inl i =>
    obtain ⟨_|i,hi⟩ := i
    · left
      simp [chain,e,rowDeriv]
    · exact Or.inr ⟨Sum.inl ⟨i,by omega⟩,by simp [Fin.ext_iff],_,e_deriv i⟩
  | inr j =>
    obtain ⟨_|j,hj⟩ := j
    · left
      simp [chain,second,rowDeriv]
    · exact Or.inr ⟨Sum.inr ⟨j,by omega⟩,by simp [Fin.ext_iff],_,second_deriv c j⟩

theorem chain_raise (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hu : u ≤ m) (hv : v ≤ m+2)
    (σ : Fin q ≃ Fin u ⊕ Fin v) :
    globalRaise (theta p m (chain (auxRatio (p*q) m) ∘ σ)) ∈ ordinary p m q := by
  let c := auxRatio (p*q) m
  let T := chain c ∘ σ
  have ht (i) : InK (p*q) m (T i) := chain_mem _ hu hv (σ i)
  have hx (i) : theta p m (update T i (rowDeriv (T i))) = 0 := by
    rcases chain_closed c (σ i) with h | ⟨j,hj,d,hd⟩
    · have hz : rowDeriv (T i) = (0:ℂ) • T i := h.trans (zero_smul ℂ _).symm
      rw [hz,theta_smul,zero_smul]
    · obtain ⟨k,rfl⟩ := σ.surjective j
      have hk : k ≠ i := fun he=>hj (congrArg σ he)
      have he : rowDeriv (T i) = d • T k := hd
      rw [he,theta_smul,theta_duplicate p m _ hk,smul_zero]
      rw [update_of_ne hk,update_self]
  have h := raise_theta_mod hp hm T ht
  simpa only [hx,Finset.sum_const_zero,sub_zero] using h

theorem sum_grade (σ : Fin q ≃ Fin u ⊕ Fin v) :
    2 * (∑ i,grade (σ i)) = u*(u+1) + v*(v-1) := by
  have hs (r : ℕ) : (∑ i : Fin r,i.val) = r.choose 2 := by
    simpa only [Finset.sum_range_id,Nat.choose_two_right,id] using
      Fin.sum_univ_eq_sum_range (fun j=>j) r
  rw [Equiv.sum_comp σ,Fintype.sum_sum_type]
  simp only [grade,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,hs,mul_add,twice_pairs]
  cases u with
  | zero => simp
  | succ u =>
    rw [Nat.succ_sub_one]
    ring

theorem chain_weight (p m : ℕ) (σ : Fin q ≃ Fin u ⊕ Fin v) {J : ℕ}
    (hw : (q+1)*(m+2) = 2*(m+3)+u*(u+1)+v*(v-1)+J) :
    zLinear (p*q+m) Finset.univ (theta p m (chain (auxRatio (p*q) m) ∘ σ)) =
      (J:ℂ) • theta p m (chain (auxRatio (p*q) m) ∘ σ) := by
  apply theta_weight _ _ (fun i=>grade (σ i)) (fun i=>chain_grade _ _)
  rw [mul_add 2,sum_grade]
  omega

end FQHEResearch.Exciton
