import FQHEResearch.JainA01LocalStatistics
import FQHEResearch.JainA01PhysicalRiesz
import FQHEResearch.JainCalibrationSlices

open MvPolynomial Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainA01LocalRieszDirection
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

def sixCut (p : ℕ) : ℕ := 15*p+3

noncomputable def label16 (p : ℕ) (a b : Bool) : Fin 6→₀ℕ :=
  exp6 (fun i=>eq16Six p a b (endpointColFrame i))

theorem label16_degree (p : ℕ) (hp : 0<p) (a b : Bool) :
    (∑ i:Fin 6,label16 p a b i)=sixCut p := by
  have h:=shifted16_degree p hp a b
  unfold totalDegree6 shifted16 at h
  simp only [exp6_apply,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  unfold sixCut label16
  simp only [exp6_apply]
  omega

/-- The physical Eq22 ordinary coefficients, including the
literal p-dependent prefactors and zero a10 weight. -/
noncomputable def ellWeight (p : ℕ) (z : Bool×Bool) : ℂ :=
  if z.1 then (if z.2 then (3*(p:ℂ)+1)^2 else 0)
  else if z.2 then 9*(p:ℂ)^3+43*(p:ℂ)^2+19*(p:ℂ)+1
  else -4*((p:ℂ)-1)^2*(2*(p:ℂ)+1)

/-- Out-of-cap ordinary coefficient is exactly zero; it is
not made into a spurious physical orbital. -/
noncomputable def unboundedRiesz (M : ℕ) (d : Fin 6→₀ℕ) : H 5 M :=
  if h:∀ i,d i≤M then coefficientRiesz (fun i=>⟨d i,by have hi:=h i; omega⟩)
  else 0

theorem unboundedRiesz_inner (M : ℕ) (d : Fin 6→₀ℕ) (x : H 5 M) :
    @inner ℂ _ _ (unboundedRiesz M d) x=
      MvPolynomial.coeff d ((physicalEquiv 5 M).symm x).val := by
  classical
  obtain ⟨f,rfl⟩:=(physicalEquiv 5 M).surjective x
  rw [LinearEquiv.symm_apply_apply]
  unfold unboundedRiesz
  split
  · rename_i h
    rw [coefficientRiesz_inner,coeffH_apply]
    change MvPolynomial.coeff (configExponent (fun i=>⟨d i,by have hi:=h i; omega⟩)) f.val=_
    have he : configExponent (fun i=>⟨d i,by have hi:=h i; omega⟩ : Config 5 M)=d := by
      ext i
      rfl
    rw [he]
  · rename_i h
    rw [inner_zero_left]
    by_contra hz
    obtain ⟨i,hi⟩:=not_forall.mp h
    have hc:= MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr (Ne.symm hz))
    exact hi (hc.trans (f.prop i))

noncomputable def rawLocalRiesz (p M : ℕ) : H 5 M :=
  ∑ z:Bool×Bool,star (ellWeight p z)•unboundedRiesz M (label16 p z.1 z.2)

noncomputable def ellLocal (p M : ℕ) (x : H 5 M) : ℂ :=
  ∑ z:Bool×Bool,ellWeight p z*MvPolynomial.coeff (label16 p z.1 z.2)
    ((physicalEquiv 5 M).symm x).val

theorem rawLocalRiesz_inner (p M : ℕ) (x : H 5 M) :
    @inner ℂ _ _ (rawLocalRiesz p M) x=ellLocal p M x := by
  classical
  unfold rawLocalRiesz ellLocal
  induction (Finset.univ : Finset (Bool×Bool)) using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,inner_add_left,ih,inner_smul_left,unboundedRiesz_inner]
    have hs : (starRingEnd ℂ) (star (ellWeight p i))=ellWeight p i:=star_star _
    rw [hs]

/-- True local exchange sector intersected with true physical
highest-weight s sector, as stipulated by original L317. -/
noncomputable def exchangeSpace (p M : ℕ) : Submodule ℂ (H 5 M) :=
  ⨅ σ : Equiv.Perm (Fin 6),LinearMap.ker (permH σ-(((sign σ:ℤ):ℂ)^(p-1))•LinearMap.id)

theorem exchange_mem (p M : ℕ) (x : H 5 M) :
    x∈exchangeSpace p M ↔ ∀ σ : Equiv.Perm (Fin 6),
      permH σ x=(((sign σ:ℤ):ℂ)^(p-1))•x := by
  simp [exchangeSpace,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

noncomputable def statPeak (p M : ℕ) : Submodule ℂ (H 5 M) :=
  peakSpace Finset.univ (sixCut p)⊓exchangeSpace p M

noncomputable def statPeakProj (p M : ℕ) : H 5 M→ₗ[ℂ]H 5 M :=
  (statPeak p M).subtype.comp (statPeak p M).orthogonalProjection.toLinearMap

theorem peak_of_exchange (p M : ℕ) (x : H 5 M) (hx : x∈exchangeSpace p M) :
    peakProjection Finset.univ (sixCut p) x∈statPeak p M := by
  refine ⟨((peakSpace (M:=M) Finset.univ (sixCut p)).orthogonalProjection x).prop,?_⟩
  apply (exchange_mem p M _).mpr
  intro σ
  rw [← permH_peakProjection,((exchange_mem p M x).mp hx) σ,map_smul]

theorem statPeakProj_self (p M : ℕ) (x : H 5 M) (hx : x∈statPeak p M) :
    statPeakProj p M x=x := by
  let K:=statPeak p M
  let y:=statPeakProj p M x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have hm : x-y∈K:=K.sub_mem hx hy
  have hh:=inner_self_eq_zero.mp ((Submodule.mem_orthogonal K (x-y)).mp hz _ hm)
  exact (sub_eq_zero.mp hh).symm

theorem statPeakProj_zero (p M : ℕ) (x : H 5 M) (hx : x∈(statPeak p M)ᗮ) :
    statPeakProj p M x=0 := by
  change ((statPeak p M).orthogonalProjection x:H 5 M)=((0:statPeak p M):H 5 M)
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]
  exact hx

theorem statPeak_eq_peak_on_exchange (p M : ℕ) (x : H 5 M) (hx : x∈exchangeSpace p M) :
    statPeakProj p M x=peakProjection Finset.univ (sixCut p) x := by
  let y:=peakProjection Finset.univ (sixCut p) x
  have hy : y∈statPeak p M:=peak_of_exchange p M x hx
  have horth : x-y∈(peakSpace (M:=M) Finset.univ (sixCut p))ᗮ :=
    (peakSpace (M:=M) Finset.univ (sixCut p)).sub_orthogonalProjection_mem_orthogonal x
  have horth' : x-y∈(statPeak p M)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    exact (Submodule.mem_orthogonal _ _).mp horth u hu.1
  change statPeakProj p M x=y
  calc
    _=statPeakProj p M (y+(x-y)):=by congr 1; abel
    _=y:=by rw [map_add,statPeakProj_self p M y hy,statPeakProj_zero p M _ horth',add_zero]

theorem statPeakProj_adjoint (p M : ℕ) (y x : H 5 M) :
    @inner ℂ _ _ (statPeakProj p M y) x=@inner ℂ _ _ y (statPeakProj p M x) := by
  let K:=statPeak p M
  let u:=statPeakProj p M y
  let v:=statPeakProj p M x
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

/-- Original local directional Riesz vector, correctly projected
to the physical exchange-statistics and highest-weight space. -/
noncomputable def localDirection (p M : ℕ) : H 5 M :=
  statPeakProj p M (rawLocalRiesz p M)

theorem localDirection_mem (p M : ℕ) : localDirection p M∈statPeak p M :=
  ((statPeak p M).orthogonalProjection (rawLocalRiesz p M)).prop

/-- Actual local directional Riesz inner product is exactly Eq22
on every local state with empty lower channels and correct statistics.
No arbitrary metric or postulated functional-to-projector equality. -/
theorem localDirection_inner (p M : ℕ) (hp : 0<p) (x : H 5 M)
    (hx : x∈exchangeSpace p M) (hhigh : x∈highRelativeSpan Finset.univ (sixCut p)) :
    @inner ℂ _ _ (localDirection p M) x=ellLocal p M x := by
  unfold localDirection
  rw [statPeakProj_adjoint,statPeak_eq_peak_on_exchange p M x hx]
  rw [rawLocalRiesz_inner]
  unfold ellLocal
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

end FQHEResearch.JainA01LocalRieszDirection
