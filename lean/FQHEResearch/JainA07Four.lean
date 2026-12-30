import FQHEResearch.JainA07Multiplicity

/-! Equation (107). At flux six, the four-particle Vandermonde
is retained by the full low-channel projector and annihilated by
the selected order-ten projector. -/

namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators
open JainA02PhysicalHilbert JainA02AngularProjector JainA02PhysicalH0
open JainA01HighestProjection JainA02PhysicalDelta JainA02AlgebraicZeroUpper
open JainA08Occupation JainA06

noncomputable def exampleFour : FluxSpace 3 6 :=
  ⟨Delta 3,fun i => by rw [Delta_coordinate_degree]; decide⟩

noncomputable def orderTen : Direction 3 6 :=
  singleColumn 6 (p:=2) (by decide) (by decide) (by decide)

theorem example_stats : Statistics 2 exampleFour.val := by
  intro σ
  change MvPolynomial.rename σ (Delta 3) = _
  rw [Delta_rename,show (2:ℕ)-1=1 by decide,pow_one]
  rfl

theorem example_ne : physicalEquiv _ _ exampleFour ≠ 0 := by
  apply (map_ne_zero_iff _ (physicalEquiv 3 6).injective).mpr
  exact fun he => Delta_ne 3 (congrArg Subtype.val he)

theorem example_peak : physicalEquiv _ _ exampleFour ∈ peakSpace Finset.univ 6 := by
  rw [peak_flux_iff]
  constructor
  · apply Subtype.ext
    simpa only [pow_one] using Delta_raising 3 1
  · apply (weight_grade _).mpr
    simpa only [pow_one,show (3+1).choose 2 * 1 = 6 by decide] using Delta_grade 3 1

theorem example_full :
    lowProjector Finset.univ 12 (physicalEquiv _ _ exampleFour) =
      physicalEquiv _ _ exampleFour := by
  have h := (peak_flux_iff _).mp example_peak
  have he : physicalEquiv _ _ exampleFour ∈ lowRelativeSpan Finset.univ 12 :=
    Submodule.subset_span ⟨exampleFour,6,0,by decide,h.1,h.2,rfl⟩
  exact Submodule.eq_orthogonalProjection_of_mem_orthogonal
    (K:=lowRelativeSpan Finset.univ 12) he (by rw [sub_self]; exact Submodule.zero_mem _)

theorem example_selected :
    onSubset orderTen Finset.univ (physicalEquiv _ _ exampleFour) = 0 :=
  (satisfies_self orderTen example_stats).mpr
    (Pass.distinct orderTen example_peak (show (10:ℕ) ≠ 6 by decide)) _

theorem distinct_projectors :
    lowProjector (N:=3) (M:=6) Finset.univ 12 ≠ onSubset orderTen Finset.univ := by
  intro he
  have h := example_full
  rw [he,example_selected] at h
  exact example_ne h.symm

end FQHEResearch.JainA07