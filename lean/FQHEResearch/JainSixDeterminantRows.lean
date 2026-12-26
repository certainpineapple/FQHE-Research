import FQHEResearch.JainSlaterGroups
import Mathlib.Data.Real.Basic

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixDeterminantRows

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual Leibniz multilinearity in a single specified row.
This is proved directly so the fixed six-row rebase can reuse
it without any additional determinant API or rank assumption. -/
theorem det_row_linear (A B C : Matrix I I ℝ) (r : I) (u v : ℝ)
    (hB : ∀ i j,i≠r→A i j=B i j)
    (hC : ∀ i j,i≠r→A i j=C i j)
    (hr : ∀ j,A r j=u*B r j+v*C r j) :
    A.det=u*B.det+v*C.det := by
  classical
  have hprod (σ : Equiv.Perm I) :
      (∏ i,A (σ i) i)=u*(∏ i,B (σ i) i)+v*(∏ i,C (σ i) i) := by
    let j := σ.symm r
    have hj : σ j=r := σ.apply_symm_apply r
    let T := ∏ i∈Finset.univ.erase j,A (σ i) i
    have hBT : (∏ i∈Finset.univ.erase j,B (σ i) i)=T := by
      unfold T
      apply Finset.prod_congr rfl
      intro i hi
      have hne : σ i≠r := by
        intro h
        exact (Finset.ne_of_mem_erase hi) (σ.injective (h.trans hj.symm))
      exact (hB (σ i) i hne).symm
    have hCT : (∏ i∈Finset.univ.erase j,C (σ i) i)=T := by
      unfold T
      apply Finset.prod_congr rfl
      intro i hi
      have hne : σ i≠r := by
        intro h
        exact (Finset.ne_of_mem_erase hi) (σ.injective (h.trans hj.symm))
      exact (hC (σ i) i hne).symm
    have hpa : (∏ i,A (σ i) i)=A r j*T := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i=>A (σ i) i) (Finset.mem_univ j),hj]
    have hpb : (∏ i,B (σ i) i)=B r j*T := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i=>B (σ i) i) (Finset.mem_univ j),hj,hBT]
    have hpc : (∏ i,C (σ i) i)=C r j*T := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i=>C (σ i) i) (Finset.mem_univ j),hj,hCT]
    rw [hpa,hpb,hpc,hr]
    ring
  rw [Matrix.det_apply,Matrix.det_apply,Matrix.det_apply,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hprod]
  simp only [Units.smul_def,zsmul_eq_mul]
  ring

/-- Literal equality of two rows implies zero determinant over ℝ.
The signed exchange proof does not require a separate matrix rank
lemma and uses the same determinant convention as the actual Slater. -/
theorem det_two_equal_rows (A : Matrix I I ℝ) (r s : I) (hne : r≠s)
    (h : ∀ j,A r j=A s j) : A.det=0 := by
  classical
  let τ := Equiv.swap r s
  have he : A.submatrix τ id=A := by
    apply Matrix.ext
    intro i j
    by_cases hi : i=r
    · subst i
      simp [τ,h j]
    · by_cases hj : i=s
      · subst i
        simp [τ,h j]
      · simp [τ,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hd := Matrix.det_permute τ A
  rw [he,show sign τ=(-1) by exact sign_swap hne] at hd
  norm_num at hd
  linarith

end FQHEResearch.JainSixDeterminantRows
