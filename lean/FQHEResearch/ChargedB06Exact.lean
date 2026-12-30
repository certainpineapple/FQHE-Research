import FQHEResearch.ChargedB06Multiplets

/-! Paper II, B.28–B.31, seven and eight electrons. The fluxes are
6p+2 and 7p+3. All subspaces on the physical side use the exchange
sector and the positive original Hamiltonian of Paper I. -/

open Module
namespace FQHEResearch.ChargedB06
open Shell JainA09Invariant
open Exciton (polynomial)

structure SmallShells (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) : Prop where
  one : finrank ℂ (seven p g g6) = 10
  one_spins : SpinSum [2,1,0,0] (seven p g g6)
  two : finrank ℂ (eight p g g6) = 60
  two_spins : SpinSum [4,4,3,2,2,2,2,2,1,1,0,0,0,0] (eight p g g6)
  included : cf p ≤ eight p g g6
  image : (cf p).map (polynomial 7 (p*7+3)) =
    LinearMap.range (chargedPowerActualLinear p 3 7)
  occupations : ∀ C : Lift,
    (cf p).map (polynomial 7 (p*7+3)) =
      branch p C upper ⊔ branch p C mixed ⊔ branch p C Shell.lower
  independent : ∀ C : Lift, LinearIndependent ℂ (projected p C)
  sizes : ∀ C : Lift, finrank ℂ (branch p C upper) = 15 ∧
    finrank ℂ (branch p C mixed) = 24 ∧ finrank ℂ (branch p C Shell.lower) = 6
  lowest : finrank ℂ (LinearMap.range (chargedB02IntegralAll p 3)) = 15
  ordinary : finrank ℂ (cf p) = 45
  ordinary_spins : SpinSum [4,4,3,2,2,2,1,0,0] (cf p)
  full : eight p g g6 = cf p ⊔ remainder p g g6
  extra : finrank ℂ (quotientSpace p g g6) = 15
  quotient : Function.Bijective (classMap (eight p g g6) (cf p))
  stable : Invariant Finset.univ (eight p g g6) ∧ Invariant Finset.univ (cf p)
  extra_spins : SpinSum [2,2,1,0,0] (remainder p g g6)

theorem small_shells {p : ℕ} {g : ℕ → ℝ} {g6 : ℝ} (hp : 1 ≤ p)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) : SmallShells p g g6 := by
  have hi := cf_le hp hg hg6
  have he := (cf_image hp).trans (ordinary_image p)
  exact {
    one := seven_dimension hp hg hg6
    one_spins := seven_decomposition hp hg hg6
    two := eight_dimension hp hg hg6
    two_spins := eight_decomposition hp hg hg6
    included := hi
    image := he
    occupations := fun C => he.trans (occupations_exhaust p hp C).symm
    independent := projected_independent p hp
    sizes := occupation_dimensions p hp
    lowest := lowest_image p hp
    ordinary := cf_dimension hp
    ordinary_spins := cf_decomposition hp
    full := split_space hi
    extra := quotient_dimension hp hg hg6
    quotient := classMap_bijective hi
    stable := ⟨kernel_invariant hg hg6,cf_invariant hp⟩
    extra_spins := remainder_decomposition hp hg hg6
  }

end FQHEResearch.ChargedB06
