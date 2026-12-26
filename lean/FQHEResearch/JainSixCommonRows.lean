import FQHEResearch.JainSixRowPairs
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

open Matrix
namespace FQHEResearch.JainSixCommonRows
open FQHEResearch.JainSixRowPairs

abbrev I := Fin 6

/-- Exact restricted physical row at a shifted displacement d.
Output matching is preserved for constant/Euler row operations. -/
noncomputable def rowAt (a m : I→ℕ) (d : ℕ) (c e : ℝ) : I→ℝ :=
  fun j=>if a j+d=m j then c+e*(a j:ℝ) else 0

/-- The five fixed six-body rows and the final linear
combination of multiplication/Euler at shifted displacement 3.
After removal of common particle shifts these are precisely
∂,1,E,z,zE and z²(c+e E). -/
noncomputable def commonSix (a m : I→ℕ) (c e : ℝ) : Matrix I I ℝ :=
  fun i j=> ![rowAt a m 0 0 1 j,
    rowAt a m 1 1 0 j,rowAt a m 1 0 1 j,
    rowAt a m 2 1 0 j,rowAt a m 2 0 1 j,
    rowAt a m 3 c e j] i

noncomputable def firstPhysicalPair (a m : I→ℕ) (M c e : ℝ) : Matrix I I ℝ :=
  replacePair (commonSix a m c e) 1 2
    (rowLin 1 1 (rowAt a m 1 1 0) (rowAt a m 1 0 1))
    (rowLin (M+1) (-1) (rowAt a m 1 1 0) (rowAt a m 1 0 1))

noncomputable def bothPhysicalPairs (a m : I→ℕ) (M c e : ℝ) : Matrix I I ℝ :=
  replacePair (firstPhysicalPair a m M c e) 3 4
    (rowLin 2 1 (rowAt a m 2 1 0) (rowAt a m 2 0 1))
    (rowLin M (-1) (rowAt a m 2 1 0) (rowAt a m 2 0 1))

/-- Literal physical row basis at six saturation: boundary
false is lower row (a+3), true is upper row (M−1−a). -/
noncomputable def physicalSix (a m : I→ℕ) (M : ℝ) (upper : Bool) : Matrix I I ℝ :=
  fun i j=> ![rowAt a m 0 0 1 j,
    rowAt a m 1 1 1 j,rowAt a m 1 (M+1) (-1) j,
    rowAt a m 2 2 1 j,rowAt a m 2 M (-1) j,
    rowAt a m 3 (if upper then M-1 else 3) (if upper then -1 else 1) j] i

theorem rowLin_at (a m : I→ℕ) (d : ℕ) (c e : ℝ) :
    rowLin c e (rowAt a m d 1 0) (rowAt a m d 0 1)=rowAt a m d c e := by
  funext j
  by_cases h : a j+d=m j <;> simp [rowLin,rowAt,h]

theorem common_pair1_identity (a m : I→ℕ) (c e : ℝ) :
    replacePair (commonSix a m c e) 1 2 (rowAt a m 1 1 0) (rowAt a m 1 0 1)=
      commonSix a m c e := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> simp [replacePair,commonSix]

theorem common_pair2_identity (a m : I→ℕ) (M c e : ℝ) :
    replacePair (firstPhysicalPair a m M c e) 3 4 (rowAt a m 2 1 0) (rowAt a m 2 0 1)=
      firstPhysicalPair a m M c e := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> simp [replacePair,firstPhysicalPair,commonSix]

theorem physicalSix_eq (a m : I→ℕ) (M : ℝ) (upper : Bool) :
    physicalSix a m M upper=bothPhysicalPairs a m M
      (if upper then M-1 else 3) (if upper then -1 else 1) := by
  unfold bothPhysicalPairs firstPhysicalPair
  simp only [rowLin_at]
  apply Matrix.ext
  intro i j
  fin_cases i <;> simp [physicalSix,replacePair,commonSix]

/-- Exact physical repeated-row determinants each supply the
nonzero M+2 factor (signed here by row order), with no residual
dependence on spectator values in the internal row basis. -/
theorem bothPhysicalPairs_det (a m : I→ℕ) (M c e : ℝ) :
    (bothPhysicalPairs a m M c e).det=(M+2)^2*(commonSix a m c e).det := by
  unfold bothPhysicalPairs
  rw [pair_change _ 3 4 (by decide) 2 1 M (-1),common_pair2_identity]
  unfold firstPhysicalPair
  rw [pair_change _ 1 2 (by decide) 1 1 (M+1) (-1),common_pair1_identity]
  ring

/-- Final boundary row is exactly a linear combination of two
fixed six-variable coefficient matrices, with coefficients c,e.
Both fixed matrices are independent of physical flux M. -/
theorem commonSix_last_linear (a m : I→ℕ) (c e : ℝ) :
    (commonSix a m c e).det=
      c*(commonSix a m 1 0).det+e*(commonSix a m 0 1).det := by
  apply FQHEResearch.JainSixDeterminantRows.det_row_linear _ _ _ (5 : I) c e
  · intro i j hi
    fin_cases i <;> simp [commonSix] at hi ⊢
  · intro i j hi
    fin_cases i <;> simp [commonSix] at hi ⊢
  · intro j
    simp only [commonSix]
    by_cases h : a j+3=m j <;> simp [rowAt,h] <;> ring

/-- The exact native internal six determinant, for either
physical boundary row, lies in the same two fixed determinants:
commonSix with constant or Euler final row. No assumed rank. -/
theorem physicalSix_two_directions (a m : I→ℕ) (M : ℝ) (upper : Bool) :
    (physicalSix a m M upper).det=
      (M+2)^2*((if upper then M-1 else 3)*(commonSix a m 1 0).det+
        (if upper then -1 else 1)*(commonSix a m 0 1).det) := by
  rw [physicalSix_eq,bothPhysicalPairs_det,commonSix_last_linear]

end FQHEResearch.JainSixCommonRows
