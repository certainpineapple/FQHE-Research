import FQHEResearch.JainSixDeterminantRows
import Mathlib.Tactic.Linarith

open Matrix Equiv Equiv.Perm
namespace FQHEResearch.JainSixRowPairs

variable {I : Type*} [Fintype I] [DecidableEq I]
open FQHEResearch.JainSixDeterminantRows

def replacePair (A : Matrix I I ℝ) (r s : I) (f g : I→ℝ) : Matrix I I ℝ :=
  fun i j=>if i=r then f j else if i=s then g j else A i j

noncomputable def rowLin (u v : ℝ) (f g : I→ℝ) : I→ℝ :=
  fun j=>u*f j+v*g j

theorem pair_left_linear (A : Matrix I I ℝ) (r s : I) (u v : ℝ)
    (f g h : I→ℝ) :
    (replacePair A r s (rowLin u v f g) h).det=
      u*(replacePair A r s f h).det+v*(replacePair A r s g h).det := by
  apply det_row_linear _ _ _ r u v
  · intro i j hi
    simp [replacePair,hi]
  · intro i j hi
    simp [replacePair,hi]
  · intro j
    simp [replacePair,rowLin]

theorem pair_right_linear (A : Matrix I I ℝ) (r s : I) (hne : r≠s)
    (u v : ℝ) (f g h : I→ℝ) :
    (replacePair A r s f (rowLin u v g h)).det=
      u*(replacePair A r s f g).det+v*(replacePair A r s f h).det := by
  apply det_row_linear _ _ _ s u v
  · intro i j hi
    simp [replacePair,hi]
  · intro i j hi
    simp [replacePair,hi]
  · intro j
    simp [replacePair,rowLin,Ne.symm hne]

theorem pair_diag_zero (A : Matrix I I ℝ) (r s : I) (hne : r≠s)
    (f : I→ℝ) : (replacePair A r s f f).det=0 := by
  apply det_two_equal_rows _ r s hne
  intro j
  simp [replacePair,Ne.symm hne]

theorem pair_swap_neg (A : Matrix I I ℝ) (r s : I) (hne : r≠s)
    (f g : I→ℝ) :
    (replacePair A r s g f).det= -(replacePair A r s f g).det := by
  let τ := Equiv.swap r s
  have he : (replacePair A r s f g).submatrix τ id=replacePair A r s g f := by
    apply Matrix.ext
    intro i j
    by_cases hi : i=r
    · subst i
      simp [replacePair,τ,Ne.symm hne]
    · by_cases hj : i=s
      · subst i
        simp [replacePair,τ,hne,Ne.symm hne]
      · simp [replacePair,τ,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  have hd := Matrix.det_permute τ (replacePair A r s f g)
  rw [he,show sign τ=(-1) by exact sign_swap hne] at hd
  simpa [Units.smul_def,zsmul_eq_mul] using hd

/-- Literal determinant transformation for an arbitrary pair of
rows, by the determinant uc−vb of its 2×2 coefficient map. -/
theorem pair_change (A : Matrix I I ℝ) (r s : I) (hne : r≠s)
    (u v b c : ℝ) (f g : I→ℝ) :
    (replacePair A r s (rowLin u v f g) (rowLin b c f g)).det=
      (u*c-v*b)*(replacePair A r s f g).det := by
  rw [pair_left_linear A r s u v f g (rowLin b c f g),
    pair_right_linear A r s hne b c f f g,
    pair_right_linear A r s hne b c g f g,
    pair_diag_zero A r s hne f,pair_diag_zero A r s hne g,
    pair_swap_neg A r s hne f g]
  ring

end FQHEResearch.JainSixRowPairs
