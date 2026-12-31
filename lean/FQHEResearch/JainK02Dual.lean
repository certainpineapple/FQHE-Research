import FQHEResearch.JainK02Span
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! H1. Read off one of the nine multiplication-first columns.
The functional is defined on the full labelled coefficient space. -/

namespace FQHEResearch.JainK02Dual
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Witness JainK01Expansion JainK01Columns JainA08Orbit JainK02Nine

noncomputable def nine (i : Fin 9) := JainK02Before.col (labels i)

theorem cover : graded 8 2 72 ≤ Submodule.span ℂ (Set.range nine) := by
  rw [JainK02Before.span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,hg,rfl⟩
  obtain ⟨i,σ,rfl⟩ := order ha hg
  have he : JainK02Before.col (labels i ∘ σ) = character 2 σ • nine i := by
    funext x
    rw [nine,JainK02Before.col,JainK02Before.col,← Function.comp_assoc,
      slater_expansion,permute_rows,Pi.smul_apply,smul_eq_mul,slater_expansion]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem valid (i : Fin 9) : grade 2 72 (labels i) := by
  unfold grade
  fin_cases i <;> decide +kernel

theorem free : LinearIndependent ℂ nine := by
  have hs : Submodule.span ℂ (Set.range col) ≤ Submodule.span ℂ (Set.range nine) := by
    apply le_trans _ cover
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨labels i,column_inj _ (independent.ne_zero i),valid i,rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm _ (finrank_range_le_card _)
  letI := Module.Finite.span_of_finite ℂ (Set.finite_range nine)
  exact (finrank_span_eq_card independent).symm.le.trans (Submodule.finrank_mono hs)

theorem dual (i : Fin 9) : ∃ L : Coeffs 8 →ₗ[ℂ] ℂ, ∀ j, L (nine j) = if j = i then 1 else 0 := by
  let b := Basis.span free
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (b.coord i)
  refine ⟨L,fun j => ?_⟩
  have h := DFunLike.congr_fun hL (b j)
  change L (b j).val = b.coord i (b j) at h
  simpa [b,Basis.coord_apply,Basis.span_apply,Finsupp.single_apply,eq_comm] using h

end FQHEResearch.JainK02Dual
