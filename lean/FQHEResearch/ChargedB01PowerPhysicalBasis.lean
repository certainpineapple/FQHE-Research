import FQHEResearch.ChargedB01PowerLiteralMap
import FQHEResearch.ChargedB01SpinorInverseBounds

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Row from arbitrary p inversion coordinates, in exact B.3
row space. Bounds do not depend on the nonzero κ premise. -/
noncomputable def chargedPowerPhysicalBasisRow (p m q : ℕ) (r : Fin 2 × Fin (m+2)) :
    chargedPowerLiteralE p m q :=
  ⟨(chargedPowerBasisA (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) r,
      chargedPowerBasisB r), by
    apply chargedPowerRow_fg_inverse_bound (m+1) _ _ _ _ _
    · rfl
    · apply (chargedQP_degree_iff_coeff (m+1) _).1
      unfold chargedBasisF
      split_ifs
      · rw [natDegree_X_pow]; omega
      · simp
    · apply (chargedQP_degree_iff_coeff (m+1) _).1
      unfold chargedBasisG
      split_ifs
      · simp
      · rw [natDegree_X_pow]; omega⟩

noncomputable def chargedPowerPhysicalBasisF (p m q : ℕ) (r : Fin 2 × Fin (m+2)) : ℂ[X] :=
  chargedB01SpinorF ((p*q:ℕ):ℂ) (m:ℂ)
    (chargedPowerPhysicalBasisRow p m q r).val.1 (chargedPowerPhysicalBasisRow p m q r).val.2

noncomputable def chargedPowerPhysicalBasisG (p m q : ℕ) (r : Fin 2 × Fin (m+2)) : ℂ[X] :=
  chargedB01SpinorG ((p*q:ℕ):ℂ) (m:ℂ)
    (chargedPowerPhysicalBasisRow p m q r).val.1 (chargedPowerPhysicalBasisRow p m q r).val.2

theorem chargedPowerPhysicalDen_nonzero (p m q : ℕ) :
    ((p*q:ℕ):ℂ)+(m:ℂ)+2≠0 := by
  exact_mod_cast (show p*q+m+2≠0 by omega)

theorem chargedPowerPhysicalBasis_bounds (p m q : ℕ) (r : Fin 2 × Fin (m+2)) :
    chargedB01SpinorBounds m (chargedPowerPhysicalBasisF p m q r) (chargedPowerPhysicalBasisG p m q r) :=
  chargedB01Spinor_inverse_bounds m _ (chargedPowerPhysicalBasisRow p m q r)
    (chargedPowerPhysicalDen_nonzero p m q)

theorem chargedPowerPhysicalBasis_AB (p m q : ℕ) (r : Fin 2 × Fin (m+2)) :
    chargedB01SpinorA ((p*q:ℕ):ℂ) (m:ℂ)
      (chargedPowerPhysicalBasisF p m q r) (chargedPowerPhysicalBasisG p m q r) =
      chargedPowerBasisA (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) r ∧
    chargedB01SpinorB (chargedPowerPhysicalBasisF p m q r) (chargedPowerPhysicalBasisG p m q r) =
      chargedPowerBasisB r := by
  exact ⟨chargedB01Spinor_inverse_A _ _ _ _ (chargedPowerPhysicalDen_nonzero p m q),
    chargedB01Spinor_inverse_B _ _ _ _⟩

end FQHEResearch
