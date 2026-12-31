import FQHEResearch.PairedH03Powers
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonzero input remains nonzero at some configuration of
pairwise distinct centers. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03

theorem select_centers {a : ℕ} {Q : MvPolynomial (Fin a) ℂ} (hn : Q ≠ 0) :
    ∃ z : Fin a → ℂ, Function.Injective z ∧ eval z Q ≠ 0 := by
  letI := poly_domain (Fin a)
  let D : MvPolynomial (Fin a) ℂ := ∏ i, ∏ l ∈ univ.erase i, (X l-X i)
  have hD : D ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    apply prod_ne_zero_iff.mpr
    intro l hl
    exact sub_ne_zero.mpr fun h => (mem_erase.mp hl).1 (X_injective h)
  by_contra he
  apply mul_ne_zero hD hn
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_zero]
  by_cases h : eval z Q = 0
  · exact mul_eq_zero_of_right _ h
  apply mul_eq_zero_of_left
  have hi : ¬Function.Injective z := fun hi => he ⟨z,hi,h⟩
  unfold Function.Injective at hi
  push_neg at hi
  obtain ⟨l,i,hl,hn'⟩ := hi
  unfold D
  rw [map_prod]
  apply prod_eq_zero (mem_univ i)
  rw [map_prod]
  apply prod_eq_zero (mem_erase.mpr ⟨hn',mem_univ l⟩)
  simp [hl]

end FQHEResearch.PairedH03
