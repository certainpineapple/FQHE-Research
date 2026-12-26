import FQHEResearch.JainA02OriginalSixEmpty
import FQHEResearch.JainA02AngularProjector

open scoped BigOperators
namespace FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA02PhysicalH0

/-- Exact physical highest-weight sector of local deficit c.
No arbitrary vector space or phenomenological channel. -/
noncomputable def peakSpace {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) : Submodule ℂ (H N M) :=
  LinearMap.ker (transport (raiseFlux S)) ⊓
    LinearMap.ker (transport (zFlux S)-weightAt M S c•LinearMap.id)

theorem peak_mem {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (x : H N M) :
    x∈peakSpace S c ↔
      transport (raiseFlux S) x=0 ∧ transport (zFlux S) x=weightAt M S c•x := by
  simp [peakSpace,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

noncomputable def peakProjection {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) : H N M→ₗ[ℂ]H N M :=
  (peakSpace S c).subtype.comp (peakSpace (M:=M) S c).orthogonalProjection.toLinearMap

theorem peakProjection_zero {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (x : H N M) :
    peakProjection S c x=0 ↔ x∈(peakSpace S c)ᗮ := by
  change ((peakSpace S c).orthogonalProjection x:H N M)=
    ((0:peakSpace (M:=M) S c):H N M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]

theorem peakProjection_self {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (x : H N M)
    (hx : x∈peakSpace S c) : peakProjection S c x=x := by
  let K:=peakSpace (M:=M) S c
  let y:=peakProjection S c x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have hm : x-y∈K:=K.sub_mem hx hy
  have hh:=inner_self_eq_zero.mp ((Submodule.mem_orthogonal K (x-y)).mp hz _ hm)
  exact (sub_eq_zero.mp hh).symm

noncomputable def physicalCoeffL {N M : ℕ} (b : Config N M) : H N M→ₗ[ℂ]ℂ where
  toFun x:=coeffVector ((physicalEquiv N M).symm x) b
  map_add' x y:=by simp only [map_add,Pi.add_apply]
  map_smul' r x:=by simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem coeffH_apply {N M : ℕ} (b : Config N M) (f : FluxSpace N M) :
    physicalCoeffL b (physicalEquiv N M f)=coeffVector f b := by
  change coeffVector ((physicalEquiv N M).symm ((physicalEquiv N M) f)) b=_
  rw [LinearEquiv.symm_apply_apply]

theorem descendant_flux_weight {N M : ℕ} (S : Finset (Fin (N+1)))
    (f : FluxSpace N M) (m r : ℕ) (hZ : zFlux S f=weightAt M S m•f) :
    zFlux S (descent (lowerFlux S) r f)=weightAt M S (m+r)•descent (lowerFlux S) r f := by
  have h:=descend_weight (raiseFlux S) (lowerFlux S) (zFlux S) (actual_flux_lie S)
    f (weightAt M S m) hZ r
  rw [show weightAt M S m-2*(r:ℂ)=weightAt M S (m+r) by
    unfold weightAt; push_cast; ring] at h
  exact h

/-- A true angular descendant with different total local ordinary
degree cannot contribute to the specified monomial coefficient. -/
theorem descendant_coeff_zero {N M : ℕ} (S : Finset (Fin (N+1)))
    (f : FluxSpace N M) (m r c : ℕ) (hZ : zFlux S f=weightAt M S m•f)
    (b : Config N M) (hb : configDeficit S b=c) (hne : c≠m+r) :
    coeffVector (descent (lowerFlux S) r f) b=0 := by
  have h:=congrArg (fun x:FluxSpace N M=>coeffVector x b)
    (descendant_flux_weight S f m r hZ)
  change coeffVector (zFlux S (descent (lowerFlux S) r f)) b=
    coeffVector (weightAt M S (m+r)•descent (lowerFlux S) r f) b at h
  rw [zFlux_coeff] at h
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
  have he : configTwiceZ S b=weightAt M S c := by
    unfold configTwiceZ weightAt
    rw [hb]
  rw [he] at h
  have hh : (weightAt M S c-weightAt M S (m+r))*
      coeffVector (descent (lowerFlux S) r f) b=0 := by
    rw [sub_mul,h,sub_self]
  exact (mul_eq_zero.mp hh).resolve_left
    (sub_ne_zero.mpr (fun hz=>hne (weightAt_injective M S hz)))

theorem descendant_peak_orthogonal {N M : ℕ} (S : Finset (Fin (N+1)))
    (f : FluxSpace N M) (m r c : ℕ) (hZ : zFlux S f=weightAt M S m•f)
    (hne : c≠m+r) :
    physicalEquiv N M (descent (lowerFlux S) r f)∈(peakSpace S c)ᗮ := by
  let x:=physicalEquiv N M (descent (lowerFlux S) r f)
  apply (Submodule.mem_orthogonal (peakSpace (M:=M) S c) x).mpr
  intro y hy
  have hyZ := ((peak_mem S c y).mp hy).2
  have hxZ : transport (zFlux S) x=weightAt M S (m+r)•x:=by
    unfold x
    rw [transport_apply,descendant_flux_weight S f m r hZ,map_smul]
  have hh:=transport_z_adjoint S y x
  have hstar : (starRingEnd ℂ) (weightAt M S c)=weightAt M S c := by
    change star (weightAt M S c)=weightAt M S c
    simp [weightAt]
  rw [hxZ,hyZ,inner_smul_right,inner_smul_left,hstar] at hh
  have he : (weightAt M S (m+r)-weightAt M S c)*(@inner ℂ _ _ y x)=0 := by
    rw [sub_mul,hh,sub_self]
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (fun hz=>hne (weightAt_injective M S hz.symm)))

/-- Physical highest-component extraction: for every actual
state whose lower local angular channels are empty, every
actual degree-c ordinary coefficient is unchanged by projection
onto the *true* highest-weight c sector, including all multiplicities.
This is the missing bridge before applying the local Riesz seed. -/
theorem physical_peak_coeff {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ)
    (x : H N M) (hx : x∈highRelativeSpan S c) (b : Config N M)
    (hb : configDeficit S b=c) :
    physicalCoeffL b (peakProjection S c x)=physicalCoeffL b x := by
  induction hx using Submodule.span_induction with
  | mem w hw=>
    obtain ⟨f,m,r,hm,hR,hZ,rfl⟩:=hw
    by_cases he : m+r=c
    · have hm' : m=c:=by omega
      have hr : r=0:=by omega
      subst m
      subst r
      change physicalCoeffL b (peakProjection S c (physicalEquiv N M f))=_
      have hmem : physicalEquiv N M f∈peakSpace S c := by
        apply (peak_mem S c _).mpr
        rw [transport_apply,hR,map_zero,transport_apply,hZ,map_smul]
        exact ⟨rfl,rfl⟩
      rw [peakProjection_self S c _ hmem]
      rfl
    · have hproj: peakProjection S c (physicalEquiv N M (descent (lowerFlux S) r f))=0 :=
        (peakProjection_zero S c _).mpr (descendant_peak_orthogonal S f m r c hZ (Ne.symm he))
      rw [hproj,map_zero,coeffH_apply,descendant_coeff_zero S f m r c hZ b hb (Ne.symm he)]
  | zero=>simp only [map_zero]
  | add x y hx hy hx' hy'=>simp only [map_add,hx',hy']
  | smul a x hx hx'=>simp only [map_smul,hx']

/-- Same exact statement directly from actual empty lower
angular projector. This is the situation already established
for every W state by original A02 SixEmpty. -/
theorem physical_peak_coeff_low_zero {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (c : ℕ) (f : FluxSpace N M)
    (hz : lowProjector S c (physicalEquiv N M f)=0)
    (b : Config N M) (hb : configDeficit S b=c) :
    physicalCoeffL b (peakProjection S c (physicalEquiv N M f))=coeffVector f b := by
  have hrel:=(lowProjector_zero_iff S o ho c f).mp hz
  have hm:=(relativeH_mem S o c f).mpr hrel
  rw [relative_equals_highest_sectors S o ho] at hm
  rw [physical_peak_coeff S c _ hm b hb,coeffH_apply]

end FQHEResearch.JainA01HighestProjection
