import FQHEResearch.JainA10SeparationOperator

/-! Transfer A02's unitary highest-weight spanning theorem to an
arbitrary invariant polynomial subspace at finite flux. -/

namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02UnitaryHighestSpan

variable {q F : ℕ} {W : Submodule ℂ (P q)} {A : Operator q F}

noncomputable def spherePart (F : ℕ) (W : Submodule ℂ (P q)) : Submodule ℂ (H q F) :=
  W.comap ((FluxSpace q F).subtype.comp (physicalEquiv q F).symm.toLinearMap)

theorem spherePart_mem (v : FluxSpace q F) :
    physicalEquiv q F v ∈ spherePart F W ↔ v.val ∈ W := by
  change ((physicalEquiv q F).symm (physicalEquiv q F v)).val ∈ W ↔ _
  rw [LinearEquiv.symm_apply_apply]

theorem spherePart_stable (B : Operator q F)
    (hB : ∀ v : FluxSpace q F, v.val ∈ W → (B v).val ∈ W) :
    Stable (transport B) (spherePart F W) := by
  intro x hx
  obtain ⟨v,rfl⟩ := (physicalEquiv q F).surjective x
  rw [transport_apply,spherePart_mem]
  exact hB _ (spherePart_mem v |>.mp hx)

/-- No spectral hypothesis on A. Commutation with the lowering
operator propagates vanishing from all highest vectors to W. -/
theorem vanish_of_highest (hA : Rotational A) (hW : Invariant F W)
    (hh : ∀ m, ∀ v : FluxSpace q F, v.val ∈ W → Channel m v → A v = 0)
    (f : FluxSpace q F) (hf : f.val ∈ W) : A f = 0 := by
  have hspan := actual_physical_highest_span Finset.univ (spherePart F W)
    (spherePart_stable _ hW.raise) (spherePart_stable _ hW.lower)
    (spherePart_stable _ (fun _ h => hW.z h))
  have hz : spherePart F W ≤ LinearMap.ker (transport A) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,ell,j,hv,rfl⟩
    obtain ⟨v,rfl⟩ := (physicalEquiv q F).surjective x
    have hR : raiseFlux Finset.univ v = 0 := by
      apply (physicalEquiv q F).injective
      simpa only [transport_apply,map_zero] using hv.1
    have hZ : zFlux Finset.univ v = ell • v := by
      apply (physicalEquiv q F).injective
      simpa only [transport_apply,map_smul] using hv.2
    have he : A v = 0 := by
      by_cases hn : v = 0
      · rw [hn,map_zero]
      obtain ⟨m,_,hm⟩ := highest_actual_weight Finset.univ v ell hn hZ
      rw [hm] at hZ
      exact hh m v ((spherePart_mem v).mp hx) ⟨hR,hZ⟩
    have h0 (r : ℕ) : descent (lowerFlux (N:=q) (M:=F) Finset.univ) r 0 = 0 := by
      induction r with
      | zero => rfl
      | succ r ih => rw [descent,ih,map_zero]
    apply LinearMap.mem_ker.mpr
    rw [transported_descent,transport_apply,hA.descend,he,h0,map_zero]
  have h := hz ((spherePart_mem f).mpr hf)
  rw [LinearMap.mem_ker,transport_apply] at h
  exact (physicalEquiv q F).injective (h.trans (map_zero _).symm)

noncomputable def filtered (W : Submodule ℂ (P q)) (m : ℕ) : Submodule ℂ (P q) :=
  W ⊓ (relativeIdeal (N:=q) 0 Finset.univ m).restrictScalars ℂ

theorem Invariant.filtered (hW : Invariant F W) (m : ℕ) :
    Invariant F (filtered W m) where
  raise v hv := ⟨hW.raise v hv.1,
    (relative_ladder_stable _ 0 (Finset.mem_univ _) F _ hv.2).1⟩
  lower v hv := ⟨hW.lower v hv.1,
    (relative_ladder_stable _ 0 (Finset.mem_univ _) F _ hv.2).2.1⟩

end FQHEResearch.JainA10Separation
