import FQHEResearch.JainA07Energy

/-! A strict trace inequality in the physical antisymmetric space.
The comparison is valid in any orthonormal basis. -/

namespace FQHEResearch.JainA07

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def traceIn (T : fermions →ₗ[ℂ] fermions)
    (B : OrthonormalBasis I ℂ fermions) : ℝ := ∑ i, energy T (B i)

theorem basis_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (B : OrthonormalBasis I ℂ E) (C : OrthonormalBasis J ℂ E) :
    ∑ i, @inner ℂ _ _ (B i) (T (B i)) = ∑ j, @inner ℂ _ _ (C j) (T (C j)) := by
  calc
    (∑ i, @inner ℂ _ _ (B i) (T (B i))) =
        ∑ i, ∑ j, @inner ℂ _ _ (B i) (C j) * @inner ℂ _ _ (C j) (T (B i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (C.sum_inner_mul_inner _ _).symm
    _ = ∑ j, @inner ℂ _ _ (C j) (T (C j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have he := congrArg (fun x => @inner ℂ _ _ (C j) (T x)) (B.sum_repr' (C j))
      simpa only [map_sum,map_smul,inner_sum,inner_smul_right] using he

theorem omitted_on_basis (B : OrthonormalBasis I ℂ fermions) :
    ∃ i, omitted Finset.univ (B i) ≠ 0 := by
  by_contra! h
  apply omitted_witness
  rw [← B.sum_repr' witness,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero]

theorem trace_gap (B : OrthonormalBasis I ℂ fermions) :
    traceIn (compress redH) B < traceIn (compress allH) B := by
  rw [← sub_pos,traceIn,traceIn,← Finset.sum_sub_distrib]
  simp_rw [energy_gap]
  obtain ⟨i,hi⟩ := omitted_on_basis B
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨Finset.univ,Finset.mem_univ _,
    pow_pos (norm_pos_iff.mpr hi) _⟩

end FQHEResearch.JainA07