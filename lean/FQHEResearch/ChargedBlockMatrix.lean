import FQHEResearch.ChargedMatrixLeftInverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedBlockMatrix {a d : ℕ} (M : Fin a→Fin d→ℂ) :
    (Fin 2 × Fin a)→(Fin 2 × Fin d)→ℂ :=
  fun i j=>if i.1=j.1 then M i.2 j.2 else 0

theorem chargedBlockMatrix_apply {a d : ℕ} (M : Fin a→Fin d→ℂ)
    (x : Fin 2 × Fin d→ℂ) (i : Fin 2 × Fin a) :
    chargedMatrixApply (chargedBlockMatrix M) x i =
      chargedMatrixApply M (fun j=>x (i.1,j)) i.2 := by
  classical
  simp only [chargedMatrixApply, chargedBlockMatrix, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · simp

theorem chargedBlockMatrix_left_inverse {a d : ℕ}
    (M : Fin a→Fin d→ℂ) (N : Fin d→Fin a→ℂ)
    (hN : ∀ x : Fin d→ℂ, chargedMatrixApply N (chargedMatrixApply M x)=x)
    (x : Fin 2 × Fin d→ℂ) :
    chargedMatrixApply (chargedBlockMatrix N)
      (chargedMatrixApply (chargedBlockMatrix M) x)=x := by
  funext i
  rw [chargedBlockMatrix_apply]
  have he : (fun j=>chargedMatrixApply (chargedBlockMatrix M) x (i.1,j)) =
      chargedMatrixApply M (fun j=>x (i.1,j)) := by
    funext j
    exact chargedBlockMatrix_apply M x (i.1,j)
  rw [he,hN]

theorem chargedMatrixApply_comp {I J K : Type*} [Fintype J] [Fintype K]
    (M : I→J→ℂ) (N : J→K→ℂ) (x : K→ℂ) :
    chargedMatrixApply (fun i k=>∑ j, (M i j*N j k)) x =
      chargedMatrixApply M (chargedMatrixApply N x) := by
  classical
  funext i
  simp only [chargedMatrixApply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end FQHEResearch
