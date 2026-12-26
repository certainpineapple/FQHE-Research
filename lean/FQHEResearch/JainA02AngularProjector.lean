import FQHEResearch.JainA02PhysicalRelative
import FQHEResearch.JainA02CasimirSector

open scoped BigOperators
namespace FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxDeficit
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02CasimirSector

noncomputable def lowRelativeSpan {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    Submodule ℂ (H N M) :=
  Submodule.span ℂ {w | ∃ f : FluxSpace N M,∃ m r : ℕ,m<c ∧
    raiseFlux S f=0 ∧ zFlux S f=weightAt M S m•f ∧
    w=physicalEquiv N M (descent (lowerFlux S) r f)}

theorem weight_natural {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M)
    (m : ℕ) (hf : f≠0) (hR : raiseFlux S f=0) (hZ : zFlux S f=weightAt M S m•f) :
    ∃ j : ℕ,weightAt M S m=(j:ℂ) := by
  classical
  have hn : ∃ r,descent (lowerFlux S) r f=0 := ⟨_,actual_lowering_nilpotent S f⟩
  let r:=Nat.find hn
  have hz : descent (lowerFlux S) r f=0:=Nat.find_spec hn
  have hp : 0<r:=by
    by_contra h
    have h0:r=0:=by omega
    rw [h0] at hz
    exact hf hz
  have hprev : descent (lowerFlux S) (r-1) f≠0:=fun h=>by
    have hh : r≤r-1 := Nat.find_min' hn h
    omega
  have hnext : descent (lowerFlux S) (r-1+1) f=0:=by
    rw [show r-1+1=r by omega]
    exact hz
  exact ⟨r-1,first_zero_highest_integer _ _ _ (actual_flux_lie S) _ _ hR hZ _ hprev hnext⟩

noncomputable def angularCasimir {N M : ℕ} (S : Finset (Fin (N+1))) : H N M→ₗ[ℂ]H N M :=
  casimir4 (transport (raiseFlux S)) (transport (lowerFlux S)) (transport (zFlux S))

theorem angularCasimir_adjoint {N M : ℕ} (S : Finset (Fin (N+1))) (x y : H N M) :
    @inner ℂ _ _ x (angularCasimir S y)=@inner ℂ _ _ (angularCasimir S x) y := by
  unfold angularCasimir casimir4
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,inner_add_right,inner_add_left,
    inner_smul_right,inner_smul_left,star_ofNat,smul_eq_mul]
  rw [transport_z_adjoint,transport_z_adjoint,transport_lower_adjoint,transport_raise_adjoint,transport_z_adjoint]
  simp only [map_ofNat]

theorem actual_descendant_Casimir {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M) (m r : ℕ)
    (hR : raiseFlux S f=0) (hZ : zFlux S f=weightAt M S m•f) :
    angularCasimir S (physicalEquiv N M (descent (lowerFlux S) r f))=
      (weightAt M S m*(weightAt M S m+2))•physicalEquiv N M (descent (lowerFlux S) r f) := by
  rw [← transported_descent]
  apply casimir_descendant _ _ _ (transport_lie _ _ _ (actual_flux_lie S))
  · rw [transport_apply,hR,map_zero]
  · rw [transport_apply,hZ,map_smul]

/-- Distinct actual highest angular deficits have orthogonal
entire multiplets. No choice of multiplicity basis. -/
theorem different_deficit_orthogonal {N M : ℕ} (S : Finset (Fin (N+1))) (f g : FluxSpace N M)
    (m k r t : ℕ) (hne : m≠k)
    (hfR : raiseFlux S f=0) (hfZ : zFlux S f=weightAt M S m•f)
    (hgR : raiseFlux S g=0) (hgZ : zFlux S g=weightAt M S k•g) :
    @inner ℂ _ _ (physicalEquiv N M (descent (lowerFlux S) r f))
      (physicalEquiv N M (descent (lowerFlux S) t g))=0 := by
  by_cases hf : f=0
  · have h (j : ℕ) : descent (lowerFlux (M:=M) S) j 0=0 := by induction j with | zero=>rfl | succ j ih=>rw [descent,ih,map_zero]
    rw [hf,h,map_zero,inner_zero_left]
  by_cases hg : g=0
  · have h (j : ℕ) : descent (lowerFlux (M:=M) S) j 0=0 := by induction j with | zero=>rfl | succ j ih=>rw [descent,ih,map_zero]
    rw [hg,h,map_zero,inner_zero_right]
  obtain ⟨j,hj⟩:=weight_natural S f m hf hfR hfZ
  obtain ⟨l,hl⟩:=weight_natural S g k hg hgR hgZ
  have hjl : j≠l := fun h=>hne ((weightAt_injective M S) (hj.trans (h ▸ hl.symm)))
  have h:=angularCasimir_adjoint S (physicalEquiv N M (descent (lowerFlux S) r f))
    (physicalEquiv N M (descent (lowerFlux S) t g))
  rw [actual_descendant_Casimir S g k t hgR hgZ,actual_descendant_Casimir S f m r hfR hfZ,hj,hl] at h
  simp only [inner_smul_left,inner_smul_right,star_mul,star_add,star_natCast,star_ofNat,smul_eq_mul,
    map_mul,map_add,map_natCast,map_ofNat] at h
  exact (mul_eq_zero.mp (show (((l:ℂ)*((l:ℂ)+2))-((j:ℂ)*((j:ℂ)+2)))*_ =0 by rw [sub_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr (casimir_eigenvalues_distinct l j (Ne.symm hjl)))

theorem high_le_low_orthogonal {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    highRelativeSpan (M:=M) S c≤(lowRelativeSpan S c)ᗮ := by
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨g,k,t,hk,hgR,hgZ,rfl⟩:=hw
  apply (Submodule.mem_orthogonal (lowRelativeSpan (M:=M) S c) _).2
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv=>
    obtain ⟨f,m,r,hm,hfR,hfZ,rfl⟩:=hv
    exact different_deficit_orthogonal S f g m k r t (by omega) hfR hfZ hgR hgZ
  | zero=>exact inner_zero_left _
  | add v w hv hw hv' hw'=>rw [inner_add_left,hv',hw',add_zero]
  | smul r v hv hv'=>rw [inner_smul_left,hv',mul_zero]

theorem low_high_sup {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    lowRelativeSpan (M:=M) S c⊔highRelativeSpan S c=⊤ := by
  have hs:=actual_physical_highest_span (M:=M) S ⊤
    (fun _ _=>Submodule.mem_top) (fun _ _=>Submodule.mem_top) (fun _ _=>Submodule.mem_top)
  apply le_antisymm le_top
  rw [← hs]
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨v,hv,ell,r,hHigh,rfl⟩:=hw
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective v
  by_cases hf : f=0
  · have h (j : ℕ) : descent (transport (lowerFlux (M:=M) S)) j (0:H N M)=0 := by
      induction j with | zero=>rfl | succ j ih=>rw [descent,ih,map_zero]
    rw [hf,map_zero,h]
    exact Submodule.zero_mem _
  have hR : raiseFlux S f=0:=by
    apply (physicalEquiv N M).injective
    simpa only [transport_apply,map_zero] using hHigh.1
  have hZ : zFlux S f=ell•f:=by
    apply (physicalEquiv N M).injective
    simpa only [transport_apply,map_smul] using hHigh.2
  obtain ⟨m,hm,hell⟩:=highest_actual_weight S f ell hf hZ
  rw [hell] at hZ
  rw [transported_descent]
  by_cases hc : m<c
  · exact (le_sup_left : lowRelativeSpan S c≤_) (Submodule.subset_span ⟨f,m,r,hc,hR,hZ,rfl⟩)
  · exact (le_sup_right : highRelativeSpan S c≤_) (Submodule.subset_span ⟨f,m,r,by omega,hR,hZ,rfl⟩)

/-- Original low m angular channel orthogonal complement
is precisely the true relative-ideal subspace. -/
theorem low_orthogonal_eq_relative {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S) (c : ℕ) :
    (lowRelativeSpan (M:=M) S c)ᗮ=relativeH S o c := by
  rw [relative_equals_highest_sectors S o ho]
  apply le_antisymm _ (high_le_low_orthogonal S c)
  intro x hx
  have hmem : x∈lowRelativeSpan S c⊔highRelativeSpan S c:=by rw [low_high_sup]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hmem
  have hbo: b∈(lowRelativeSpan S c)ᗮ:=high_le_low_orthogonal S c hb
  have hao: a∈(lowRelativeSpan S c)ᗮ:=by
    have h := (lowRelativeSpan S c)ᗮ.sub_mem hx hbo
    rw [← hab,add_sub_cancel_right] at h
    exact h
  have ha0 : a=0:=inner_self_eq_zero.mp ((Submodule.mem_orthogonal (lowRelativeSpan (M:=M) S c) a).mp hao a ha)
  rw [← hab,ha0,zero_add]
  exact hb

end FQHEResearch.JainA02AngularProjector
