import FQHEResearch.PairedH01Direction
import FQHEResearch.JainA01OriginalHamiltonian

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators

/-- The projective row in ordinary electronic coefficient coordinates.
The fourth coefficient a10 has already been eliminated by E = -4 A. -/
noncomputable def weight (p : ℕ) (t : Parameter) (z : Bool × Bool) : ℂ :=
  if z.1 then (if z.2 then gamma t else 0)
  else if z.2 then beta t + ((p:ℂ)+1)*gamma t
  else alpha t + ((p:ℂ)+1)*(beta t - 4*gamma t)

noncomputable def localRow (p M : ℕ) (t : Parameter) (x : H 5 M) : ℂ :=
  ∑ z : Bool × Bool, weight p t z * coeff (label16 p z.1 z.2)
    ((physicalEquiv 5 M).symm x).val

noncomputable def rawDirection (p M : ℕ) (t : Parameter) : H 5 M :=
  ∑ z : Bool × Bool, star (weight p t z) • unboundedRiesz M (label16 p z.1 z.2)

theorem raw_inner (p M : ℕ) (t : Parameter) (x : H 5 M) :
    @inner ℂ _ _ (rawDirection p M t) x = localRow p M t x := by
  unfold rawDirection localRow
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro z _
  rw [inner_smul_left, unboundedRiesz_inner]
  rw [show (starRingEnd ℂ) (star (weight p t z)) = weight p t z from star_star _]

/-- Spherical highest-weight direction in the physical exchange sector. -/
noncomputable def direction (p M : ℕ) (t : Parameter) : H 5 M :=
  statPeakProj p M (rawDirection p M t)

theorem direction_mem (p M : ℕ) (t : Parameter) :
    direction p M t ∈ statPeak p M :=
  ((statPeak p M).orthogonalProjection (rawDirection p M t)).prop

theorem direction_inner (p M : ℕ) (hp : 0 < p) (t : Parameter) (x : H 5 M)
    (hx : x ∈ exchangeSpace p M) (hhigh : x ∈ highRelativeSpan Finset.univ (sixCut p)) :
    @inner ℂ _ _ (direction p M t) x = localRow p M t x := by
  unfold direction
  rw [statPeakProj_adjoint, statPeak_eq_peak_on_exchange p M x hx, raw_inner]
  unfold localRow
  apply Finset.sum_congr rfl
  intro z _
  rw [← unboundedRiesz_inner, ← unboundedRiesz_inner]
  unfold unboundedRiesz
  split
  · rename_i h
    rw [coefficientRiesz_inner, coefficientRiesz_inner]
    have he : configDeficit Finset.univ (fun i => ⟨label16 p z.1 z.2 i,
        by have hi := h i; omega⟩ : Config 5 M) = sixCut p :=
      label16_degree p hp z.1 z.2
    rw [physical_peak_coeff Finset.univ (sixCut p) x hhigh _ he]
  · simp

end FQHEResearch.PairedH01
