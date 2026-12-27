import FQHEResearch.ChargedB01PowerSwapPolynomial
import FQHEResearch.ChargedB01PowerFluxVacancy

namespace FQHEResearch

/-- The odd-p physical projection is Bose-symmetric. -/
theorem chargedPowerActualProjection_bosonic (k m q : ℕ)
    (v : chargedLiteralExterior m (q+1)) (a b : Fin (q+1)) (hne : a≠b) :
    MvPolynomial.rename (Equiv.swap a b) (chargedPowerActualProjection (2*k+1) m q v)=
      chargedPowerActualProjection (2*k+1) m q v := by
  rw [chargedPowerActualProjection_swap (2*k+1) m q v a b hne,
    chargedB01PowerParity_odd, map_one, one_mul]

/-- The positive even-p physical projection is Fermi-antisymmetric. -/
theorem chargedPowerActualProjection_fermionic (k m q : ℕ)
    (v : chargedLiteralExterior m (q+1)) (a b : Fin (q+1)) (hne : a≠b) :
    MvPolynomial.rename (Equiv.swap a b) (chargedPowerActualProjection (2*(k+1)) m q v)=
      -chargedPowerActualProjection (2*(k+1)) m q v := by
  rw [chargedPowerActualProjection_swap (2*(k+1)) m q v a b hne,
    chargedB01PowerParity_even, map_neg, map_one, neg_one_mul]

end FQHEResearch
