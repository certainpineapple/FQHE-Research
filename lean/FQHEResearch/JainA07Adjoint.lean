import FQHEResearch.JainA07Series

/-! The series is Hermitian in the actual monomial metric.
It fixes every vector killed by the physical raising operator. -/

namespace FQHEResearch.JainA07
open JainA02LadderAlgebra JainA02PhysicalHilbert

variable {k M : ℕ}

theorem down_adjoint (f g : H k M) (r : ℕ) :
    @inner ℂ _ _ f (descent down r g) = @inner ℂ _ _ (descent up r f) g := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [descent,down,transport_lower_adjoint,descent_shift up]
    exact ih _

theorem block_adjoint (f g : H k M) (r : ℕ) :
    @inner ℂ _ _ f (block r g) = @inner ℂ _ _ (block r f) g := by
  rw [block,block,down_adjoint]
  conv_rhs => rw [← inner_conj_symm]
  rw [down_adjoint,inner_conj_symm]

theorem series_adjoint (f g : H k M) (n t : ℕ) :
    @inner ℂ _ _ f (series n t g) = @inner ℂ _ _ (series n t f) g := by
  rw [series,inner_sum,series,sum_inner]
  apply Finset.sum_congr rfl
  intro r _
  rw [inner_smul_right,inner_smul_left,b_real,block_adjoint]

theorem series_fixed {f : H k M} (hf : up f = 0) (n t : ℕ) : series n t f = f := by
  rw [series,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos t))]
  · rw [b_zero,one_smul]
    rfl
  intro r _ hr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [block,descent_shift up,hf,descent_zero,descent_zero,smul_zero]

end FQHEResearch.JainA07