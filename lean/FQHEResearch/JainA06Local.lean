import FQHEResearch.JainA06Span
import FQHEResearch.JainA06PairChannels

/-! §13. The two-, three-, four- and five-body statements for a
single cluster at any magnetic flux. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper

variable {p k M : ℕ}

noncomputable def pairDirection (M p : ℕ) (i : PairIndex p) : Direction 1 M :=
  ⟨pairDeficit p i,realize M (Delta 1 ^ pairDeficit p i),
    realize_peak (Delta_raising _ _) (pair_power_grade _)⟩

theorem pair_high_iff (f : FluxSpace 1 M) (hf : Before p f.val) :
    (∀ i, Pass (pairDirection M p i) (physicalEquiv 1 M f)) ↔
    physicalEquiv 1 M f ∈ highRelativeSpan Finset.univ (cutoff p 2) := by
  apply pass_high_iff _ pair_lt _ hf
  intro g d h hb hr hz ht
  obtain ⟨i,rfl,a,ha⟩ := pair_line h hb hr hz ht
  exact ⟨i,a,realize_multiple ha⟩

theorem column_high_iff (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4)
    (f : FluxSpace k M) (hf : Before p f.val) :
    Pass (singleColumn M hp hl hu) (physicalEquiv k M f) ↔
    physicalEquiv k M f ∈ highRelativeSpan Finset.univ (cutoff p (k+1)) := by
  let Q := fun _ : Unit => singleColumn M hp hl hu
  have hq : Covers Q p (cutoff p (k+1)) := by
    intro g d h hb hr hz ht
    obtain ⟨_,a,ha⟩ := column_line hp hl hu h (fun he => hb (Subtype.ext he))
      (congrArg Subtype.val hr) ((weight_grade g).mp hz) ht
    exact ⟨(),a,realize_multiple ha⟩
  simpa only [Q,forall_const] using pass_high_iff Q
    (fun _ => (column_spec hp hl hu).2.2.2.2) hq hf

theorem high_relative_iff (S : Finset (Fin (k+1))) (c : ℕ)
    (f : FluxSpace k M) (o : Fin (k+1)) (ho : o ∈ S) :
    physicalEquiv k M f ∈ highRelativeSpan S c ↔ f.val ∈ relativeIdeal o S c := by
  rw [← relative_equals_highest_sectors S o ho,relativeH_mem]

theorem column_nonzero (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4)
    (hm : bottomFlux p k ≤ M) : (singleColumn M hp hl hu).v ≠ 0 := by
  change realize M (column p k) ≠ 0
  rw [realize_eq (column_bound hp hl hu hm)]
  exact (map_ne_zero_iff _ (physicalEquiv k M).injective).mpr
    (fun h => (column_spec hp hl hu).1 (congrArg Subtype.val h))

theorem pair_nonzero (p : ℕ) (i : PairIndex p) (hm : p-1 ≤ M) :
    (pairDirection M p i).v ≠ 0 := by
  have ht : pairDeficit p i < p-1 := pair_lt i
  change realize M (Delta 1 ^ pairDeficit p i) ≠ 0
  rw [realize_eq (pair_flux (ht.le.trans hm))]
  exact (map_ne_zero_iff _ (physicalEquiv 1 M).injective).mpr
    (fun h => pow_ne_zero _ (Delta_ne 1) (congrArg Subtype.val h))

end FQHEResearch.JainA06
