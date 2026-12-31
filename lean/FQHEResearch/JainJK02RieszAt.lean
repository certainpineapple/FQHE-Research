import FQHEResearch.JainA01LocalRieszDirection

open MvPolynomial Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainJK02RieszAt
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainCalibrationSlices
open FQHEResearch.JainSixDirectionPolynomials

/-- Exact unscaled manuscript coefficients after A,B,C are expanded
into ordinary electronic coefficients. p and t vary independently. -/
noncomputable def ellWeightAt (p : ℕ) (t : ℂ) (z : Bool×Bool) : ℂ :=
  if z.1 then (if z.2 then t^2 else 0)
  else if z.2 then 12*t-8+((p:ℂ)+1)*t^2
  else 16*(t-1)+(12*t-8)*((p:ℂ)+1)-4*((p:ℂ)+1)*t^2

noncomputable def rawLocalRieszAt (p M : ℕ) (t : ℂ) : H 5 M :=
  ∑ z:Bool×Bool,star (ellWeightAt p t z)•unboundedRiesz M (label16 p z.1 z.2)

noncomputable def ellLocalAt (p M : ℕ) (t : ℂ) (x : H 5 M) : ℂ :=
  ∑ z:Bool×Bool,ellWeightAt p t z*MvPolynomial.coeff (label16 p z.1 z.2)
    ((physicalEquiv 5 M).symm x).val

theorem rawLocalRieszAt_inner (p M : ℕ) (t : ℂ) (x : H 5 M) :
    @inner ℂ _ _ (rawLocalRieszAt p M t) x=ellLocalAt p M t x := by
  classical
  unfold rawLocalRieszAt ellLocalAt
  induction (Finset.univ : Finset (Bool×Bool)) using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,inner_add_left,ih,inner_smul_left,unboundedRiesz_inner]
    have hs : (starRingEnd ℂ) (star (ellWeightAt p t i))=ellWeightAt p t i:=star_star _
    rw [hs]

/-- Original local directional Riesz vector, correctly projected
to the physical exchange-statistics and highest-weight space. -/
noncomputable def localDirectionAt (p M : ℕ) (t : ℂ) : H 5 M :=
  statPeakProj p M (rawLocalRieszAt p M t)

theorem localDirectionAt_mem (p M : ℕ) (t : ℂ) : localDirectionAt p M t∈statPeak p M :=
  ((statPeak p M).orthogonalProjection (rawLocalRieszAt p M t)).prop

/-- Actual local directional Riesz inner product is exactly the varying manuscript row
on every local state with empty lower channels and correct statistics.
No arbitrary metric or postulated functional-to-projector equality. -/
theorem localDirectionAt_inner (p M : ℕ) (t : ℂ) (hp : 0<p) (x : H 5 M)
    (hx : x∈exchangeSpace p M) (hhigh : x∈highRelativeSpan Finset.univ (sixCut p)) :
    @inner ℂ _ _ (localDirectionAt p M t) x=ellLocalAt p M t x := by
  unfold localDirectionAt
  rw [statPeakProj_adjoint,statPeak_eq_peak_on_exchange p M x hx]
  rw [rawLocalRieszAt_inner]
  unfold ellLocalAt
  apply Finset.sum_congr rfl
  intro z _
  have hd:=label16_degree p hp z.1 z.2
  rw [← unboundedRiesz_inner,← unboundedRiesz_inner]
  unfold unboundedRiesz
  split
  · rename_i h
    rw [coefficientRiesz_inner,coefficientRiesz_inner]
    have he : configDeficit Finset.univ (fun i=>⟨label16 p z.1 z.2 i,by have hi:=h i; omega⟩:Config 5 M)=sixCut p := by
      exact hd
    rw [physical_peak_coeff Finset.univ (sixCut p) x hhigh _ he]
  · simp

end FQHEResearch.JainJK02RieszAt
