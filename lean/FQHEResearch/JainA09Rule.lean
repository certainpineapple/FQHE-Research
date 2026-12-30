import FQHEResearch.JainA09Pole

/-! Paper I, §26. The exact rule for a degree-t angular test. -/

namespace FQHEResearch.JainA09Rule
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA09Ladder
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Pole

variable {N M t : ℕ} {S : Finset (Fin (N+1))} {o : Fin (N+1)}
variable {W : Submodule ℂ (H N M)}

noncomputable def accepted (S : Finset (Fin (N+1))) (t : ℕ)
    (A : Submodule ℂ (H N M)) := core S (A.comap (pole S t))

theorem pole_on_high (S : Finset (Fin (N+1))) (t : ℕ) :
    highRelativeSpan (M:=M) S t ≤ (peakSpace S t).comap (pole S t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,m,r,hm,hR,hZ,rfl⟩
  change pole S t (physicalEquiv _ _ (descent (lowerFlux S) r f)) ∈ peakSpace S t
  rw [pole_weight _ (descendant_flux_weight S f m r hZ)]
  split
  · rename_i he
    have hm' : m = t := by omega
    have hr : r = 0 := by omega
    subst m r
    rw [descent,peak_mem,transport_apply,transport_apply,hR,hZ,map_zero,map_smul]
    exact ⟨rfl,rfl⟩
  · exact Submodule.zero_mem _

theorem pole_above (S : Finset (Fin (N+1))) (t : ℕ) :
    highRelativeSpan (M:=M) S (t+1) ≤ LinearMap.ker (pole S t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,m,r,hm,_,hZ,rfl⟩
  change pole S t (physicalEquiv _ _ (descent (lowerFlux S) r f)) = 0
  rw [pole_weight _ (descendant_flux_weight S f m r hZ),if_neg (by omega)]

theorem accepted_high {A : Submodule ℂ (H N M)}
    (ht : 2*t ≤ S.card*M) (ha : A ≤ LinearMap.ker (transport (raiseFlux S))) :
    accepted S t A ≤ highRelativeSpan S t := by
  apply invariant_induction (core_invariant _ _)
  intro f m hn hf hR hZ r
  suffices t ≤ m from Submodule.subset_span ⟨f,m,r,this,hR,hZ,rfl⟩
  by_contra h
  obtain ⟨hz,hne⟩ := crossing_not_highest hn hR hZ (by omega : m < t) ht
  have hx := descent_mem _ _ (core_invariant _ _).lower _ hf (t-m)
  rw [transported_descent] at hx
  have hp := (Submodule.mem_comap.mp (core_le _ _ hx))
  rw [pole_weight _ hz,if_pos rfl] at hp
  have he := LinearMap.mem_ker.mp (ha hp)
  rw [transport_apply,map_eq_zero_iff _ (physicalEquiv N M).injective] at he
  exact hne he

set_option maxHeartbeats 600000 in
/-- All lower multiplets are excluded. The degree-t highest
weight must lie in W, while every higher multiplet is free. -/
theorem rotation_rule (ho : o ∈ S) (ht : 2*t ≤ S.card*M) (hW : Invariant S W) :
    accepted S t (peakSpace S t ⊓ W) =
    highRelativeSpan S t ⊓ (highRelativeSpan S (t+1) ⊔ W) := by
  apply le_antisymm
  · refine le_inf (accepted_high ht (fun _ hx => hx.1.1)) ?_
    apply invariant_induction (core_invariant _ _)
    intro f m hn hf hR hZ r
    by_cases h : m = t
    · subst m
      have hp := Submodule.mem_comap.mp (core_le _ _ hf)
      rw [pole_weight _ hZ,if_pos rfl] at hp
      rw [← transported_descent]
      exact (le_sup_right : W ≤ _) (descent_mem _ W hW.lower _ hp.2 r)
    · have hm := accepted_high ht (A:=peakSpace S t ⊓ W) (fun _ hx => hx.1.1) hf
      rw [← relative_equals_highest_sectors S o ho,relativeH_mem,
        highest_relative_iff S o ho t m f hn hR hZ] at hm
      exact (le_sup_left : highRelativeSpan S (t+1) ≤ _)
        (Submodule.subset_span ⟨f,m,r,by omega,hR,hZ,rfl⟩)
  · apply le_core ((invariant_high ho t).inf ((invariant_high ho (t+1)).sup hW))
    intro x hx
    rw [Submodule.mem_comap,Submodule.mem_inf]
    refine ⟨(Submodule.mem_comap.mp (pole_on_high S t hx.1)),?_⟩
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx.2
    rw [← he,map_add,LinearMap.mem_ker.mp (pole_above S t hy),zero_add]
    exact stable_pole hW t z hz

end FQHEResearch.JainA09Rule
