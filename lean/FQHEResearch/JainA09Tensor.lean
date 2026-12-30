import FQHEResearch.JainA09Spectator

/-! Paper I, §26. Spectator extraction commutes with the full
pole map and detects each highest-weight condition. -/

namespace FQHEResearch.JainA09Tensor
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA06
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09SixLocal
open FQHEResearch.JainA09Spectator

variable {N M k : ℕ} {J : Type*} [Fintype J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (v : J → Fin (M+1))

def cluster (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) := Finset.univ.map (inside e)

theorem extract_R (x : H N M) :
    sliceH e v (transport (raiseFlux (cluster e)) x) =
      transport (raiseFlux Finset.univ) (sliceH e v x) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [transport_apply,sliceH_apply,sliceH_apply,transport_apply,← slice_raise]
  rfl

theorem extract_L (x : H N M) :
    sliceH e v (transport (lowerFlux (cluster e)) x) =
      transport (lowerFlux Finset.univ) (sliceH e v x) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [transport_apply,sliceH_apply,sliceH_apply,transport_apply,← slice_lower]
  rfl

theorem extract_Z (x : H N M) :
    sliceH e v (transport (zFlux (cluster e)) x) =
      transport (zFlux Finset.univ) (sliceH e v x) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [transport_apply,sliceH_apply,sliceH_apply,transport_apply,← slice_z]
  rfl

theorem extract_peak (x : H N M) (t : ℕ) :
    x ∈ peakSpace (cluster e) t ↔ ∀ v, sliceH e v x ∈ peakSpace Finset.univ t := by
  have he : weightAt M (cluster e) t = weightAt (N:=k) M Finset.univ t := by
    simp [weightAt,cluster]
  simp only [peak_mem,he,← extract_R,← extract_Z]
  constructor
  · rintro ⟨hr,hz⟩ v
    rw [hr,hz,map_zero,map_smul]
    exact ⟨rfl,rfl⟩
  · intro h
    refine ⟨slice_separates e _ (fun v => (h v).1),sub_eq_zero.mp (slice_separates e _ ?_)⟩
    intro v
    rw [map_sub,map_smul,(h v).2,sub_self]

theorem extract_pole (x : H N M) (t : ℕ) :
    sliceH e v (pole (cluster e) t x) = pole Finset.univ t (sliceH e v x) := by
  let D := (sliceH e v).comp (pole (cluster e) t) - (pole Finset.univ t).comp (sliceH e v)
  suffices (⊤ : Submodule ℂ (H N M)) ≤ LinearMap.ker D from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (this (show x ∈ (⊤ : Submodule ℂ (H N M)) from Submodule.mem_top)))
  have hinv : Invariant (cluster e) (⊤ : Submodule ℂ (H N M)) :=
    ⟨fun _ _ => Submodule.mem_top,fun _ _ => Submodule.mem_top,fun _ _ => Submodule.mem_top⟩
  apply invariant_induction hinv
  intro f m _ _ _ hz r
  have h := descendant_flux_weight (cluster e) f m r hz
  have hu : zFlux Finset.univ (slice e v (descent (lowerFlux (cluster e)) r f)) =
      weightAt (N:=k) M Finset.univ (m+r) • slice e v (descent (lowerFlux (cluster e)) r f) := by
    rw [← slice_z]
    unfold cluster at h ⊢
    rw [h,map_smul]
    simp [weightAt]
  unfold D
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    pole_weight _ h,sliceH_apply,pole_weight _ hu]
  split <;> simp [sliceH_apply]

end FQHEResearch.JainA09Tensor
