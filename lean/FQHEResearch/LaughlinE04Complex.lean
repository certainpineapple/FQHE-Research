import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Matrix
variable {ι κ η : Type}

def complexVec (v : ι → ℝ) : ι → ℂ := fun i => v i
def complexMatrix (A : Matrix ι κ ℝ) : Matrix ι κ ℂ := A.map Complex.ofReal

lemma independent_complex [Fintype η] {v : η → ι → ℝ} (h : LinearIndependent ℝ v) :
    LinearIndependent ℂ (complexVec ∘ v) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc j
  have hr : (c j).re = 0 := by
    apply h (fun i => (c i).re) _ j
    funext k
    have H := congrArg Complex.re (congrFun hc k)
    simpa [Finset.sum_apply, complexVec, Complex.re_sum] using H
  have hi : (c j).im = 0 := by
    apply h (fun i => (c i).im) _ j
    funext k
    have H := congrArg Complex.im (congrFun hc k)
    simpa [Finset.sum_apply, complexVec, Complex.im_sum] using H
  exact Complex.ext hr hi

lemma span_complex {v : η → ι → ℝ} {x : ι → ℝ}
    (h : x ∈ Submodule.span ℝ (Set.range v)) :
    complexVec x ∈ Submodule.span ℂ (Set.range (complexVec ∘ v)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero =>
    rw [show complexVec (0 : ι → ℝ) = 0 by ext; simp [complexVec]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show complexVec (x+y) = complexVec x + complexVec y by ext; simp [complexVec]]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show complexVec (c • x) = (c : ℂ) • complexVec x by ext; simp [complexVec]]
    exact Submodule.smul_mem _ _ hx

theorem complex_rank [Fintype κ] (A : Matrix ι κ ℝ) : (complexMatrix A).rank = A.rank := by
  classical
  obtain ⟨η,f,hf,he,hi⟩ := exists_linearIndependent' ℝ A.col
  letI := Fintype.ofInjective f hf
  have hs : Submodule.span ℂ (Set.range (complexMatrix A).col) =
      Submodule.span ℂ (Set.range (complexVec ∘ (A.col ∘ f))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply span_complex
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self j)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f j))
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, hs, ← he,
    finrank_span_eq_card (independent_complex hi), finrank_span_eq_card hi]

def density [Fintype κ] (A : Matrix ι κ ℝ) : Matrix ι ι ℂ :=
  complexMatrix A * (complexMatrix A)ᴴ

theorem density_rank [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    (density A).rank = A.rank := by
  have hh : density A = complexMatrix (A * Aᵀ) := by
    ext i j
    simp [density, complexMatrix, Matrix.mul_apply, Complex.ofReal_sum]
  rw [hh, complex_rank, rank_self_mul_transpose]

end FQHEResearch.LaughlinE04
