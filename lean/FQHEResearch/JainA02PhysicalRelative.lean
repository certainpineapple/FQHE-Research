import FQHEResearch.JainA02FluxEigen
import FQHEResearch.JainA02RelativeOrderExact

open scoped BigOperators
namespace FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxDeficit
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen

noncomputable def relativeFlux {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (c : ℕ) :
    Submodule ℂ (FluxSpace N M) where
  carrier := {f | f.val∈relativeIdeal o S c}
  zero_mem' := by
    change (0:P N) ∈ relativeIdeal o S c
    exact Ideal.zero_mem _
  add_mem' := by
    intro f g hf hg
    change f.val+g.val ∈ relativeIdeal o S c
    exact Ideal.add_mem _ hf hg
  smul_mem' := by
    intro r f hf
    change (r • f.val) ∈ relativeIdeal o S c
    rw [Algebra.smul_def]
    change MvPolynomial.C r*f.val ∈ relativeIdeal o S c
    exact Ideal.mul_mem_left _ _ hf

noncomputable def relativeH {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (c : ℕ) :
    Submodule ℂ (H N M) := (relativeFlux (M:=M) S o c).comap (physicalEquiv N M).symm.toLinearMap

theorem relativeH_mem {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (c : ℕ) (f : FluxSpace N M) :
    physicalEquiv N M f∈relativeH S o c ↔ f.val∈relativeIdeal o S c := by
  change (physicalEquiv N M).symm (physicalEquiv N M f)∈relativeFlux S o c ↔ _
  rw [LinearEquiv.symm_apply_apply] <;> rfl

theorem relativeH_stable {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S) (c : ℕ) :
    Stable (transport (raiseFlux (M:=M) S)) (relativeH S o c) ∧
    Stable (transport (lowerFlux (M:=M) S)) (relativeH S o c) ∧
    Stable (transport (zFlux (M:=M) S)) (relativeH S o c) := by
  refine ⟨?_,?_,?_⟩ <;> intro v hv <;>
    obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective v <;>
    rw [transport_apply,relativeH_mem] <;>
    rw [relativeH_mem] at hv
  · exact (relative_ladder_stable S o ho M f.val hv).1
  · exact (relative_ladder_stable S o ho M f.val hv).2.1
  · exact (relative_ladder_stable S o ho M f.val hv).2.2

theorem highest_actual_weight {N M : ℕ} (S : Finset (Fin (N+1))) (f : FluxSpace N M)
    (ell : ℂ) (hf : f≠0) (hz : zFlux S f=ell•f) :
    ∃ m : ℕ,m≤S.card*M ∧ ell=weightAt M S m := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : Config N M,coeffVector f a≠0 := by
    by_contra h
    push_neg at h
    apply hf
    apply coeffVector_injective
    funext b
    rw [map_zero]
    exact h b
  have he:=congrArg (fun g : FluxSpace N M=>coeffVector g a) hz
  change coeffVector (zFlux S f) a=coeffVector (ell•f) a at he
  rw [zFlux_coeff,map_smul] at he
  change configTwiceZ S a*coeffVector f a=ell*coeffVector f a at he
  exact ⟨configDeficit S a,deficit_bound S a,(mul_right_cancel₀ ha he).symm⟩

theorem highest_relative_iff {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S)
    (c m : ℕ) (f : FluxSpace N M) (hf : f≠0)
    (hR : raiseFlux S f=0) (hZ : zFlux S f=weightAt M S m•f) :
    f.val∈relativeIdeal o S c ↔ c≤m := by
  have hfn : f.val≠0 := fun h=>hf (Subtype.ext h)
  have hr : clusterRaise S f.val=0:=congrArg Subtype.val hR
  have hz : clusterTwiceZ M S f.val=MvPolynomial.C (weightAt M S m)*f.val := by
    have hz' := congrArg (fun x : FluxSpace N M=>x.val) hZ
    change clusterTwiceZ M S f.val=(weightAt M S m) • f.val at hz'
    rw [Algebra.smul_def] at hz'
    exact hz'
  have he := angular_euler_deficit M m S f.val hz
  rw [relative_order_iff]
  constructor
  · intro h
    obtain ⟨d,hd,hdm⟩:=highest_nonzero_relative_witness S o ho m f.val hfn hr he
    exact hdm ▸ h d hd
  · intro h d hd
    rw [highest_exact_relative S o ho m f.val hr he d hd]
    exact h

/-- Allowed physical angular sectors span: ell=|S|M−2m with
nonnegative highest weight and m≥c. Every multiplicity
direction and its entire descending ladder is included. -/
noncomputable def highRelativeSpan {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    Submodule ℂ (H N M) :=
  Submodule.span ℂ {w | ∃ f : FluxSpace N M,∃ m r : ℕ,c≤m ∧
    raiseFlux S f=0 ∧ zFlux S f=weightAt M S m•f ∧
    w=physicalEquiv N M (descent (lowerFlux S) r f)}

theorem relative_equals_highest_sectors {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S)
    (c : ℕ) : relativeH (M:=M) S o c=highRelativeSpan S c := by
  classical
  obtain ⟨hR,hL,hZ⟩:=relativeH_stable (M:=M) S o ho c
  have hspan:=actual_physical_highest_span S (relativeH (M:=M) S o c) hR hL hZ
  apply le_antisymm
  · rw [← hspan]
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨v,hv,ell,r,hHigh,rfl⟩:=hw
    obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective v
    by_cases hf : f=0
    · have hz0 (j : ℕ) : descent (transport (lowerFlux (M:=M) S)) j (0:H N M)=0 := by
        induction j with
        | zero=>rfl
        | succ j ih=>rw [descent,ih,map_zero]
      rw [hf,map_zero,hz0]
      exact Submodule.zero_mem _
    have hr : raiseFlux S f=0:=by
      apply (physicalEquiv N M).injective
      simpa only [transport_apply,map_zero] using hHigh.1
    have hz : zFlux S f=ell•f:=by
      apply (physicalEquiv N M).injective
      simpa only [transport_apply,map_smul] using hHigh.2
    obtain ⟨m,hm,hell⟩:=highest_actual_weight S f ell hf hz
    rw [hell] at hz
    have hc: c≤m:=(highest_relative_iff S o ho c m f hf hr hz).mp ((relativeH_mem S o c f).mp hv)
    rw [transported_descent]
    exact Submodule.subset_span ⟨f,m,r,hc,hr,hz,rfl⟩
  · apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨f,m,r,hc,hr,hz,rfl⟩:=hw
    have hfmem : physicalEquiv N M f∈relativeH S o c:=by
      rw [relativeH_mem]
      by_cases hf : f=0
      · rw [hf]; exact Ideal.zero_mem _
      · exact (highest_relative_iff S o ho c m f hf hr hz).mpr hc
    rw [← transported_descent]
    exact descent_mem _ _ hL _ hfmem r

end FQHEResearch.JainA02PhysicalRelative
