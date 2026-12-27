import FQHEResearch.JainA05FiveRead

/-! Paper I, §10. Interleave multiplication and derivative rows.
The same permutation then groups both axes of the determinant,
so no permutation sign remains in the two diagonal blocks. -/

open MvPolynomial
namespace FQHEResearch.JainA05FiveBlocks
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05DoublePair
open FQHEResearch.JainA05PairJet

def eOrder : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun := Sum.elim ![0,2,4] ![1,3]
  invFun := ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2]
  left_inv := by intro x; cases x with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def dOrder : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun := Sum.elim ![1,3,4] ![0,2]
  invFun := ![.inr 0,.inl 0,.inr 1,.inl 1,.inl 2]
  left_inv := by intro x; cases x with | inl i => fin_cases i <;> rfl | inr i => fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem block_det {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (e : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (h : ∀ i j, M (e (.inl i)) (e (.inr j)) = 0) :
    M.det = (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det *
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  let a := e ∘ Sum.inl
  let b := e ∘ Sum.inr
  have he : M.submatrix e e =
      Matrix.fromBlocks (M.submatrix a a) 0 (M.submatrix b a) (M.submatrix b b) := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact h _ _
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self e M,he,Matrix.det_fromBlocks_zero₁₂]

noncomputable def eRows (p i j : ℕ) : Fin 5 → Row :=
  ![E 1,D p (Polynomial.X^i),E Polynomial.X,D p (Polynomial.X^j),E (Polynomial.X^2)]

noncomputable def dRows (p i j : ℕ) : Fin 5 → Row :=
  ![E (Polynomial.X^i),D p 1,E (Polynomial.X^j),D p Polynomial.X,D p (Polynomial.X^2)]

theorem e_zero (p i j : ℕ) (u v : ℂ) (a : Fin 3) (b : Fin 2) :
    jetMatrix p u v (eRows p i j) (eOrder (.inl a)) (eOrder (.inr b)) = 0 := by
  fin_cases a <;> fin_cases b <;> simp [jetMatrix,eRows,eOrder]

theorem d_zero (p i j : ℕ) (u v : ℂ) (a : Fin 3) (b : Fin 2) :
    jetMatrix p u v (dRows p i j) (dOrder (.inl a)) (dOrder (.inr b)) = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [jetMatrix,dRows,dOrder]

theorem e_minor (p i j : ℕ) (u v : ℂ) :
    ((jetMatrix p u v (eRows p i j)).submatrix
      (eOrder ∘ Sum.inr) (eOrder ∘ Sum.inr)).det = C (u^i*v^j-v^i*u^j) := by
  rw [Matrix.det_fin_two]
  simp [jetMatrix,eRows,eOrder]

theorem d_minor (p i j : ℕ) (u v : ℂ) :
    ((jetMatrix p u v (dRows p i j)).submatrix
      (dOrder ∘ Sum.inr) (dOrder ∘ Sum.inr)).det = C (u^i*v^j-v^i*u^j) := by
  rw [Matrix.det_fin_two]
  simp [jetMatrix,dRows,dOrder]

end FQHEResearch.JainA05FiveBlocks
