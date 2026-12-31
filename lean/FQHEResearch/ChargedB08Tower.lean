import FQHEResearch.ChargedB08Descent
import FQHEResearch.ChargedB08Zero

/-! Descendants of the coherent C.2 insertion. After each descent,
the unique highest B coefficient still carries the original tail
determinant. All states belong to the physical one-promotion step. -/

namespace FQHEResearch.Promotion
open Exciton JainA05LocalRows JainA02FluxBasis JainA02FluxOperators
open SingleQP hiding Row

variable {p m q j : ℕ} {T : Fin q → Promotion.Op}

noncomputable def topDet (p m j : ℕ) (T : Fin q → Promotion.Op) :=
  localDet p (head (b (p*q) (m+j)) T)

noncomputable def tower (p m : ℕ) (T : Fin q → Promotion.Op) : ℕ → State q
  | 0 => theta p m T
  | j+1 => descend p m q (tower p m T j)

noncomputable def factor : ℕ → ℂ
  | 0 => 1
  | j+1 => factor j * -((j:ℂ)+1)

theorem factor_ne (j : ℕ) : factor j ≠ 0 := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    exact mul_ne_zero ih (neg_ne_zero.mpr (by exact_mod_cast (show j+1≠0 by omega)))

theorem top_step (hP : 1 ≤ p*q) (hT : ∀ i, T i ∈ Shell p m q) :
    descend p m q (topDet p m j T) - (-((j:ℂ)+1)) • topDet p m (j+1) T ∈
      rest p m q (j+1) := by
  rw [topDet,down_head,down_b,head_smul,topDet,add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ => rest_mem ⟨j,Or.inr ⟨by omega,rfl⟩⟩
    (update_low i hT (rotateLow_shell .down hP _ (hT i)))

theorem leading (hP : 1 ≤ p*q) (ht : ∀ i, InK (p*q) m (T i)) (j : ℕ) :
    tower p m T j - factor j • topDet p m j T ∈ rest p m q j := by
  have hT (i) : T i ∈ Shell p m q := (ht i).low
  induction j with
  | zero =>
    simp only [tower,factor,one_smul,theta,topDet,Nat.add_zero,add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      rest_mem ⟨0,Or.inl ⟨le_rfl,rfl⟩⟩ (update_low i hT (ht i).z_low))
  | succ j ih =>
    have h := down_rest hP ih
    rw [Submodule.mem_comap,map_sub,map_smul] at h
    have hr := (rest p m q (j+1)).add_mem h
      ((rest p m q (j+1)).smul_mem (factor j) (top_step hP hT))
    rwa [smul_sub,smul_smul,sub_add_sub_cancel] at hr

theorem tower_flux (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (ht : ∀ i, InK (p*q) m (T i)) (j : ℕ) :
    tower p m T j ∈ FluxSpace q (p*q+m) := by
  induction j with
  | zero => exact theta_flux hp hm hm' T ht
  | succ j ih =>
    rw [tower,descend,electron_down]
    exact (lowerFlux Finset.univ ⟨_,ih⟩).prop

theorem head_truncate (p m : ℕ) (r : Promotion.Op) (T : Fin q → Promotion.Op)
    (hT : ∀ i, T i ∈ Shell p m q) :
    truncate q (p*q+m) (localDet p (head r T)) ∈ F p q m 1 := by
  apply truncate_mem _ {0} (by simp)
  intro i hi
  cases i using Fin.cases with
  | zero => simp at hi
  | succ i => simpa using hT i

theorem rest_truncate (p m q j : ℕ) :
    rest p m q j ≤ (F p q m 1).comap (truncate q (p*q+m)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,T,_,hT,rfl⟩
  exact head_truncate p m r T hT

theorem tower_mem (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (ht : ∀ i, InK (p*q) m (T i)) (j : ℕ) :
    tower p m T j ∈ F p q m 1 := by
  have hh := rest_truncate p m q j (leading (Nat.mul_pos hp (by omega)) ht j)
  rw [Submodule.mem_comap,map_sub,map_smul,truncate_eq (tower_flux hp hm hm' ht j)] at hh
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _
    (head_truncate p m _ T fun i => (ht i).low))).mp hh

theorem tower_U (p m j : ℕ) (T : Fin q → Promotion.Op) :
    tower p m T j ∈ U q p := by
  induction j with
  | zero => exact theta_in_U _ _ _
  | succ j ih => exact U_axis p m q .down ih

end FQHEResearch.Promotion
