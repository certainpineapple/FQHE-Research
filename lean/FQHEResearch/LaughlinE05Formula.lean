import FQHEResearch.LaughlinE05Annihilators

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] {a L : ℕ}

theorem squareFamily_diag (f : ι → Module.Dual ℝ (State a L)) (x : Ket a L) :
    squareFamily f x x = ((∑ i, Complex.normSq (value (f i) x) : ℝ) : ℂ) := by
  unfold squareFamily
  rw [squares_diag]
  exact congrArg Complex.ofReal
    (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => Complex.normSq (value (f i) x)))

theorem pairOp_zero (L : ℕ) (w : ℕ → ℝ) : pairOp L 0 w = 0 := by
  simp [pairOp]

def pairEnergy (L : ℕ) (x : Ket 2 L) : ℝ :=
  (∑ K : Fin (L+1), (Complex.normSq (value (pairOp L K.val (weightTwo K.val 1)) x) +
    Complex.normSq (value (pairOp L K.val (weightTwo K.val 3)) x))) +
      Complex.normSq (value (pairOp L (L+1) (boundaryWeight (L+1))) x)

theorem fifth_pair_diag (L : ℕ) (x : Ket 2 L) :
    fifthTerms L 2 x x = Complex.ofReal (pairEnergy L x) := by
  change squareFamily (pairFamily L) x x = _
  rw [squareFamily_diag]
  unfold pairEnergy
  congr 1
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [pairFamily,Fintype.sum_bool,add_comm]

theorem fifth_triple_diag (L : ℕ) (x : Ket 3 L) :
    fifthTerms L 3 x x = ((∑ i : Fin (L-4),
      Complex.normSq (value (tripleOp L (L+7+i.val)) x) : ℝ) : ℂ) := by
  change squareFamily (tripleFamily L) x x = _
  rw [squareFamily_diag]
  rfl

end
end FQHEResearch.LaughlinE05
