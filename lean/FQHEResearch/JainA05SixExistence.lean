import FQHEResearch.JainA05SixParent
import FQHEResearch.JainA05Eigenspace

/-! Paper I, §8. A concrete order-six Hamiltonian at the common
cutoff. Its zero eigenspace within the statistics sector has dimension one. -/

namespace FQHEResearch.JainA05SixExistence
open JainA02PhysicalHilbert JainA02FluxBasis JainA02OriginalEq13
open JainA01OriginalHamiltonian JainA05Eigenspace JainA05BodySum JainA05SixParent

variable {k p T : ℕ}

theorem parent_line (k p : ℕ) (hp : 1 ≤ p) (ht : 15*p+3 ≤ T)
    (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    sector (m:=N k) (M:=flux k p) p (interaction 6 0 (parentTerms p g g6)) 0 =
      Submodule.span ℂ {target k p hp} := by
  obtain ⟨_,_,h⟩ := original_six_suffices k p hp ht g g6 hg hg6
  apply le_antisymm
  · intro x hx
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    obtain ⟨h0,hs⟩ := (sector_mem p _ _ f).mp hx
    rw [zero_smul] at h0
    obtain ⟨a,ha⟩ := (h f hs).mp h0
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a,?_⟩
    change a • physicalEquiv _ _ (ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩) = _
    rw [← map_smul]
    exact congrArg (physicalEquiv _ _) (Subtype.ext ha.symm)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    let f := ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩
    apply (sector_mem p _ _ f).mpr
    refine ⟨?_,(native_mem k p hp).parity⟩
    rw [zero_smul]
    exact (h f (native_mem k p hp).parity).mpr ⟨1,(one_smul ℂ _).symm⟩

theorem six_suffices (k p : ℕ) (hp : 1 ≤ p) (ht : 15*p+3 ≤ T) :
    ∃ B : Terms (N k) (flux k p), CommonCutoff 6 T B ∧
      interaction 6 0 B (target k p hp) = 0 ∧
      Module.finrank ℂ (sector p (interaction 6 0 B) 0) = 1 := by
  let g : ℕ → ℝ := fun _ => 1
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  refine ⟨parentTerms p g 1, parent_cutoff p ht _ _, ?_, ?_⟩
  · have hs := (parent_line k p hp ht g 1 hg one_pos).symm ▸
      (Submodule.mem_span_singleton_self (R:=ℂ) (target k p hp))
    have h := ((sector_mem p _ _ (ZtoFlux k p ⟨physicalNative k p,native_mem k p hp⟩)).mp hs).1
    rwa [zero_smul] at h
  · rw [parent_line k p hp ht g 1 hg one_pos,finrank_span_singleton (target_ne k p hp)]

end FQHEResearch.JainA05SixExistence
