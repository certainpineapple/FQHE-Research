import FQHEResearch.JainA01HighestProjection

open scoped BigOperators
namespace FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative

/-- Literal spherical inverse-norm Riesz vector of a labelled
ordinary monomial coefficient. The tensor norm is the actually
verified product of inverse binomial norms. -/
noncomputable def coefficientRiesz {N M : ℕ} (b : Config N M) : H N M :=
  physicalEquiv N M (vectorPoly (fun a=>if a=b then (configWeight N M b)⁻¹ else 0))

theorem configWeight_ne_zero {N M : ℕ} (b : Config N M) : configWeight N M b≠0 := by
  unfold configWeight
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>weight_ne_zero M (b i))

theorem configWeight_star {N M : ℕ} (b : Config N M) :
    star (configWeight N M b)=configWeight N M b := by
  rw [weight_eq_real]
  simp [Complex.star_def]

theorem coefficientRiesz_inner {N M : ℕ} (b : Config N M) (x : H N M) :
    @inner ℂ _ _ (coefficientRiesz b) x=physicalCoeffL b x := by
  classical
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective x
  rw [coefficientRiesz,physical_inner,coeffH_apply]
  unfold weightedInner
  rw [coeff_vectorPoly]
  rw [Finset.sum_eq_single b]
  · simp only [if_pos rfl,if_true]
    have hstar : star ((configWeight N M b)⁻¹)=(configWeight N M b)⁻¹ := by
      change (starRingEnd ℂ) ((configWeight N M b)⁻¹)=_
      rw [map_inv₀]
      change (star (configWeight N M b))⁻¹=_
      rw [configWeight_star]
    rw [hstar,inv_mul_cancel₀ (configWeight_ne_zero b),one_mul]
  · intro a _ ha
    simp [ha]
  · intro hn; exact False.elim (hn (Finset.mem_univ b))

/-- The orthogonal projector on the actual highest sector is
self-adjoint in precisely the accepted physical inner product. -/
theorem peakProjection_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ)
    (y x : H N M) :
    @inner ℂ _ _ (peakProjection S c y) x=
      @inner ℂ _ _ y (peakProjection S c x) := by
  let K:=peakSpace (M:=M) S c
  let u:=peakProjection S c y
  let v:=peakProjection S c x
  have hu : u∈K:=(K.orthogonalProjection y).prop
  have hv : v∈K:=(K.orthogonalProjection x).prop
  have hx : x-v∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have hy : y-u∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal y
  have h1:=(Submodule.mem_orthogonal K (x-v)).mp hx u hu
  rw [inner_sub_right,sub_eq_zero] at h1
  have h2:=(Submodule.mem_orthogonal K (y-u)).mp hy v hv
  rw [inner_sub_right,sub_eq_zero] at h2
  have h3:=congrArg (starRingEnd ℂ) h2
  simp only [inner_conj_symm] at h3
  exact h1.trans h3.symm

/-- Exact Riesz vector of a finite list of labelled
ordinary coefficient weights, conjugated as required by the
complex inner-product convention. -/
noncomputable def linearRiesz {N M : ℕ} {I : Type*} [Fintype I]
    (b : I→Config N M) (w : I→ℂ) : H N M :=
  ∑ j,star (w j)•coefficientRiesz (b j)

theorem linearRiesz_inner {N M : ℕ} {I : Type*} [Fintype I]
    (b : I→Config N M) (w : I→ℂ) (x : H N M) :
    @inner ℂ _ _ (linearRiesz b w) x=∑ j,w j*physicalCoeffL (b j) x := by
  classical
  unfold linearRiesz
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,inner_add_left,ih,inner_smul_left,coefficientRiesz_inner]
    have hs : (starRingEnd ℂ) (star (w i))=w i:=star_star _
    rw [hs]

/-- The literal highest-sector Riesz seed tests exactly
the arbitrary specified coefficient combination on every
state for which lower channels are physically absent.
Only finite allowed labels with total local degree c enter. -/
theorem highestRiesz_inner {N M : ℕ} {I : Type*} [Fintype I]
    (S : Finset (Fin (N+1))) (c : ℕ) (b : I→Config N M) (w : I→ℂ)
    (hb : ∀ j,configDeficit S (b j)=c) (x : H N M) (hx : x∈highRelativeSpan S c) :
    @inner ℂ _ _ (peakProjection S c (linearRiesz b w)) x=
      ∑ j,w j*physicalCoeffL (b j) x := by
  rw [peakProjection_adjoint,linearRiesz_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [physical_peak_coeff S c x hx (b j) (hb j)]

end FQHEResearch.JainA01PhysicalRiesz
