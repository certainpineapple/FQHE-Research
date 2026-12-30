import FQHEResearch.JainA07Binomial

/-! One physical lowering step gives the binomial recurrence
after summing over which orbital moved. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalAdjoint JainA02FluxBasis JainA02FluxOperators
open JainA02LadderAlgebra

variable {k M : ℕ} (u v : Config k M) (r : ℕ)

theorem kernel_local (i : Fin (k+1)) :
    ∑ w, kernel u w r * localLower i w v =
      (((u i).val-(v i).val:ℕ):ℂ) * kernel u v (r+1) := by
  classical
  by_cases h : (v i).val < M
  · let w := Function.update v i (⟨(v i).val+1,by omega⟩ : Fin (M+1))
    have hw : sameOutside i v w := fun j hj => (Function.update_of_ne hj _ _).symm
    have hc : (w i).val = (v i).val + 1 := by simp [w]
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · rw [localLower,if_pos hw,lowerEntry,if_pos hc,kernel_slot _ _ _ _ _ hw hc]
    intro w' _ hne
    rw [localLower,lowerEntry]
    split_ifs with hout he
    · apply False.elim
      apply hne
      funext j
      by_cases hij : j = i
      · subst j; exact Fin.ext (he.trans hc.symm)
      · exact (hout j hij).symm.trans (hw j hij)
    all_goals rw [mul_zero]
  · rw [show (u i).val - (v i).val = 0 by omega,Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro w _
    simp [localLower,lowerEntry,show (w i).val ≠ (v i).val+1 by omega]

theorem kernel_matrix :
    ∑ w, kernel u w r * lowerMatrix Finset.univ w v =
      ((r:ℂ)+1) * kernel u v (r+1) := by
  simp only [lowerMatrix,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [kernel_local,← Finset.sum_mul,← Nat.cast_sum]
  change (gap u v:ℂ) * _ = _
  rw [kernel]
  split
  · rename_i h
    rw [h,Nat.cast_add,Nat.cast_one]
  · rw [mul_zero,mul_zero]

theorem kernel_lower (f : FluxSpace k M) :
    ∑ w, kernel u w r * coeffVector (lowerFlux Finset.univ f) w =
      ((r:ℂ)+1) * ∑ v, kernel u v (r+1) * coeffVector f v := by
  simp only [lowerFlux_coeff,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul,kernel_matrix]

theorem descent_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : V →ₗ[ℂ] V) (s : ℕ) (f : V) :
    descent L (s+1) f = descent L s (L f) := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg L ih

theorem lower_coeff (f : FluxSpace k M) :
    coeffVector (descent (V := ↥(FluxSpace k M)) (lowerFlux (N:=k) (M:=M) Finset.univ) r f) u =
      (r.factorial:ℂ) * ∑ v, kernel u v r * coeffVector f v := by
  induction r generalizing f with
  | zero => simp [descent,kernel_zero]
  | succ r ih =>
    rw [descent_shift,ih,kernel_lower,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

end FQHEResearch.JainA07