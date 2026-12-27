import FQHEResearch.ChargedB01SpinorCoordinates

namespace FQHEResearch
open Polynomial

theorem chargedB01Spinor_inverse_bounds (m : ℕ) (P : ℂ)
    (row : chargedOriginalRowSpace m P) (hd : P+(m:ℂ)+2≠0) :
    chargedB01SpinorBounds m
      (chargedB01SpinorF P (m:ℂ) row.val.1 row.val.2)
      (chargedB01SpinorG P (m:ℂ) row.val.1 row.val.2) := by
  let A := row.val.1
  let B := row.val.2
  let f := chargedB01SpinorF P (m:ℂ) A B
  have hrow : chargedCoeffBound (m+2) A ∧ chargedCoeffBound (m+3) B ∧
    A.coeff (m+1) = -P*B.coeff (m+2) := row.property
  obtain ⟨hA,hB,hTop⟩ := hrow
  have hf : chargedCoeffBound (m+2) f := by
    intro i hi
    simp only [f,chargedB01SpinorF,coeff_C_mul,coeff_sub,coeff_derivative]
    rw [hA i hi,hB (i+1) (by omega)]
    ring
  refine ⟨hf,?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    change (B+X*f).coeff (i+1)=0
    rw [coeff_add,coeff_X_mul]
    by_cases he : i=m+1
    · subst i
      have hb : f.coeff (m+1) = -B.coeff (m+2) := by
        simp only [f,chargedB01SpinorF,coeff_C_mul,coeff_sub,coeff_derivative]
        rw [hTop]
        push_cast
        field_simp [hd] <;> ring
      rw [hb]
      ring
    · rw [hB (i+1) (by omega),hf i (by omega)]
      ring

/-- Exact existence of the spinor coefficients for every original Eq5
row; no assumed identification of physical and algebraic maps. -/
theorem chargedB01SpinorRow_surjective (m : ℕ) (P : ℂ)
    (row : chargedOriginalRowSpace m P) (hd : P+(m:ℂ)+2≠0) :
    ∃ f g, chargedB01SpinorBounds m f g ∧
      (chargedB01SpinorA P (m:ℂ) f g,chargedB01SpinorB f g)=row.val := by
  refine ⟨chargedB01SpinorF P (m:ℂ) row.val.1 row.val.2,
    chargedB01SpinorG P (m:ℂ) row.val.1 row.val.2,
    chargedB01Spinor_inverse_bounds m P row hd,?_⟩
  exact Prod.ext
    (chargedB01Spinor_inverse_A P (m:ℂ) row.val.1 row.val.2 hd)
    (chargedB01Spinor_inverse_B P (m:ℂ) row.val.1 row.val.2)

/-- Specialize the nonzero inverse denominator to the actual sphere.
This includes m=0 with all N allowed by B01. -/
theorem chargedB01PhysicalDen_nonzero (m s : ℕ) :
    ((2*(s-1):ℕ):ℂ)+(m:ℂ)+2≠0 := by
  have h : 2*(s-1)+m+2≠0 := by omega
  exact_mod_cast h

end FQHEResearch
