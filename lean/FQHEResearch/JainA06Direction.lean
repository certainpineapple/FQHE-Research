import FQHEResearch.JainA06Stable
import FQHEResearch.JainA06Column
import FQHEResearch.JainA01LocalRieszDirection

/-! A single local angular-momentum multiplet. Zero is the convention
when the direction is absent at the specified magnetic flux. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02PhysicalDelta JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA02AlgebraicZeroUpper
open JainA01HighestProjection JainA01LocalRieszDirection

structure Direction (k M : ℕ) where
  m : ℕ
  v : H k M
  peak : v ∈ peakSpace Finset.univ m

variable {k M d : ℕ}

noncomputable def realize (M : ℕ) (f : P k) : H k M := by
  classical
  exact if h : f ∈ FluxSpace k M then physicalEquiv k M ⟨f,h⟩ else 0

theorem realize_eq {f : P k} (h : f ∈ FluxSpace k M) :
    realize M f = physicalEquiv k M ⟨f,h⟩ := by
  classical
  rw [realize,dif_pos h]

theorem realize_multiple {x : FluxSpace k M} {f : P k} {a : ℂ}
    (hx : x.val = C a * f) : physicalEquiv k M x = a • realize M f := by
  by_cases ha : a = 0
  · have he : x = 0 := Subtype.ext (by simpa [ha] using hx)
    rw [ha,zero_smul,he]
    exact (physicalEquiv k M).map_zero
  have hs : a⁻¹ • x.val = f := by
    rw [hx,← smul_eq_C_mul,inv_smul_smul₀ ha]
  have hm : f ∈ FluxSpace k M := by
    rw [← hs]; exact (FluxSpace k M).smul_mem _ x.prop
  rw [realize_eq hm,← map_smul]
  apply congrArg (physicalEquiv k M)
  exact Subtype.ext (show x.val = a • f by rw [smul_eq_C_mul,hx])

theorem peak_flux_iff (f : FluxSpace k M) :
    physicalEquiv k M f ∈ peakSpace Finset.univ d ↔
    raiseFlux Finset.univ f = 0 ∧
    zFlux Finset.univ f = weightAt (N:=k) M Finset.univ d • f := by
  rw [peak_mem,transport_apply,transport_apply,← map_smul,
    (physicalEquiv k M).injective.eq_iff,map_eq_zero_iff _ (physicalEquiv k M).injective]

theorem realize_peak {f : P k} (hr : globalRaise f = 0) (hd : IsHomogeneous f d) :
    realize M f ∈ peakSpace Finset.univ d := by
  classical
  unfold realize
  split
  · rw [peak_flux_iff]
    exact ⟨Subtype.ext hr,(weight_grade _).mpr hd⟩
  · exact Submodule.zero_mem _

noncomputable def singleColumn (M : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    (hl : 2 ≤ k) (hu : k ≤ 4) : Direction k M :=
  ⟨deficit p k,realize M (column p k),realize_peak (column_spec hp hl hu).2.2.1
    (column_spec hp hl hu).2.2.2.1⟩

noncomputable def sixDirection (p M : ℕ) : Direction 5 M :=
  ⟨sixCut p,localDirection p M,(localDirection_mem p M).1⟩

noncomputable def descendant (q : Direction k M) (r : ℕ) :=
  descent (transport (lowerFlux Finset.univ)) r q.v

def Pass (q : Direction k M) (x : H k M) :=
  ∀ r, @inner ℂ _ _ (descendant q r) x = 0

theorem Pass.distinct (q : Direction k M) {x : H k M} (hx : x ∈ peakSpace Finset.univ d)
    (h : q.m ≠ d) : Pass q x := by
  intro r
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective x
  obtain ⟨g,hg⟩ := (physicalEquiv k M).surjective q.v
  have hq := q.peak
  rw [← hg,peak_flux_iff] at hq
  rw [peak_flux_iff] at hx
  rw [descendant,← hg,transported_descent]
  exact different_deficit_orthogonal Finset.univ g f q.m d r 0 h hq.1 hq.2 hx.1 hx.2

end FQHEResearch.JainA06
