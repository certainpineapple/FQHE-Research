import FQHEResearch.LaughlinE05Physical

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
open Matrix Finset
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem density_span (A : Matrix ι κ ℝ) :
    Submodule.span ℂ (Set.range (density A).col) =
      Submodule.span ℂ (Set.range (complexMatrix A).col) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun k => (complexMatrix A)ᴴ k j,?_⟩
    funext i
    simp [density,Matrix.col,Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [← rank_eq_finrank_span_cols,← rank_eq_finrank_span_cols,density_rank,complex_rank]

theorem density_column (A : Matrix ι κ ℝ) (x y : ι → ℝ) :
    complexVec x + Complex.I • complexVec y ∈ Submodule.span ℂ (Set.range (density A).col) ↔
      x ∈ Submodule.span ℝ (Set.range A.col) ∧ y ∈ Submodule.span ℝ (Set.range A.col) := by
  rw [density_span]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    rw [Submodule.mem_span_range_iff_exists_fun,Submodule.mem_span_range_iff_exists_fun]
    refine ⟨⟨fun k => (c k).re,?_⟩,⟨fun k => (c k).im,?_⟩⟩
    · funext i
      simpa [Finset.sum_apply,Complex.re_sum,complexMatrix,complexVec,Matrix.col] using
        congrArg Complex.re (congrFun hc i)
    · funext i
      simpa [Finset.sum_apply,Complex.im_sum,complexMatrix,complexVec,Matrix.col] using
        congrArg Complex.im (congrFun hc i)
  · rintro ⟨hx,hy⟩
    exact Submodule.add_mem _ (span_complex hx) (Submodule.smul_mem _ _ (span_complex hy))

def sectorVector (a L S flux : ℕ) (x : Ket a L) :=
  complexVec (amplitudes a L S flux x.1) + Complex.I • complexVec (amplitudes a L S flux x.2)

/-- The target in the Hamiltonian theorem is exactly the support
of the complex density in E04, including zero-dimensional sectors. -/
theorem density_support (N m ℓ a : ℕ) (x : Ket a (ℓ-1)) :
    InSpace (schmidtSpaces N m ℓ a) x ↔
      ∀ S, sectorVector a (ℓ-1) S (m*(N-1)) x ∈
        Submodule.span ℂ (Set.range (polarDensity N m ℓ a S).col) := by
  simp only [InSpace,schmidtSpaces,Submodule.mem_iInf,Submodule.mem_comap,
    orbitalSpan,polarDensity,FQHEResearch.LaughlinE04.reduced,sectorVector,density_column,forall_and]

end
end FQHEResearch.LaughlinE05
