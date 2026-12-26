import FQHEResearch.JainSixSlaterSplit

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSlaterGroups
open FQHEResearch.JainElectronicSaturation

/-- Deterministic frame depends ONLY on n and S, not on any
Vandermonde family, output exponents, or spectator coefficients. -/
def AlignExists (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ base : Equiv.Perm (Part n),∀ i,sixCols (base i)=sixRows S i

noncomputable def canonicalBase (n : ℕ) (S : Finset ℕ) : Equiv.Perm (Part n) := by
  classical
  exact if h : AlignExists n S then Classical.choose h else Equiv.refl _

theorem canonicalBase_align {n : ℕ} (S : Finset ℕ) (h : AlignExists n S) :
    ∀ i,sixCols (canonicalBase n S i)=sixRows S i := by
  classical
  unfold canonicalBase
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem canonicalBase_of_actual_prefix {n : ℕ} (hn : 3≤n)
    (σ : Equiv.Perm (Part n)) :
    AlignExists n (rowPrefixSet hn σ) := by
  refine ⟨σ.symm,?_⟩
  have h := (six_alignment_iff hn σ (rowPrefixSet hn σ)
    (by rw [rowPrefixSet_card])).2 rfl
  intro i
  have hi := h (σ.symm i)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm

/-- If a boundary row choice is unavailable (e.g. S1 at n=3),
its entire restricted Slater determinant vanishes, without
inventing an unavailable row or a frame. -/
theorem no_alignment_det_zero {n : ℕ} (S : Finset ℕ) (h : ¬AlignExists n S)
    (A : Matrix (Part n) (Part n) ℝ) :
    (restrictedSlater A (sixRows S) sixCols).det=0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hnot : ¬ ∀ i,sixRows S (σ i)=sixCols i := by
    intro hσ
    apply h
    refine ⟨σ.symm,?_⟩
    intro i
    have hi := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  have hz : (∏ j,restrictedSlater A (sixRows S) sixCols (σ j) j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrictedSlater,hi])
  simp [hz]

/-- Fixed-frame internal/external determinant factorization.
The common sign and frame are independent of spectator assignment. -/
theorem canonical_six_block_factor {n : ℕ} (S : Finset ℕ) (h : AlignExists n S)
    (A : Matrix (Part n) (Part n) ℝ) :
    ((sign (canonicalBase n S):ℤ):ℝ)*(restrictedSlater A (sixRows S) sixCols).det=
      (displacementFiber ((restrictedSlater A (sixRows S) sixCols).submatrix id (canonicalBase n S))
        (sixRows S) false).det*
      (displacementFiber ((restrictedSlater A (sixRows S) sixCols).submatrix id (canonicalBase n S))
        (sixRows S) true).det :=
  actual_six_block_factor A S (canonicalBase n S) (canonicalBase_align S h)

end FQHEResearch.JainSixCanonicalFrame
