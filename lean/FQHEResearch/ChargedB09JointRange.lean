import FQHEResearch.ChargedB09JointSector
import FQHEResearch.ChargedB09ExteriorSpan

namespace FQHEResearch.ChargedB09

variable {I : Type*} [Fintype I] [DecidableEq I] (K H : I → ℕ)

/-- Exact total synthesis range equals the span of the allowed genuine
sorted exterior determinants. This is about the whole direct sum,
before highest weight or contact constraints. -/
theorem jointSynthesis_range :
    LinearMap.range (jointSynthesis K H) = Submodule.span ℂ
      (Set.range (fun z : JointConfig K H => exteriorSlater z.2)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [jointSynthesis_apply]
    apply Submodule.sum_mem
    intro i _
    change (∑ S : ExteriorRows (K i) (H i),
      ((restrictBlock K H i x) S / sqrtGauge S) • exteriorSlater S) ∈ _
    apply Submodule.sum_mem
    intro S _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,S⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,S⟩,rfl⟩
    let x : JointHilbert K H := EuclideanSpace.single (⟨i,S⟩ : JointConfig K H) (sqrtGauge S)
    refine ⟨x,?_⟩
    rw [jointSynthesis_apply,Finset.sum_eq_single i]
    · have he : restrictBlock K H i x = EuclideanSpace.single S (sqrtGauge S) := by
        ext T
        rw [restrictBlock_apply]
        by_cases ht : T=S
        · subst T; simp [x,EuclideanSpace.single_apply]
        · have hne : (⟨i,T⟩ : JointConfig K H) ≠ ⟨i,S⟩ := fun h =>
            ht (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [x,EuclideanSpace.single_apply,hne,ht,Ne.symm ht,Ne.symm hne]
      rw [he]
      change (∑ T : ExteriorRows (K i) (H i),
        (EuclideanSpace.single S (sqrtGauge S) T / sqrtGauge T) • exteriorSlater T) = _
      rw [Finset.sum_eq_single S]
      · simp [EuclideanSpace.single_apply,sqrtGauge_ne]
      · intro T _ hn
        simp [EuclideanSpace.single_apply,hn,Ne.symm hn]
      · simp
    · intro j _ hj
      have hz : restrictBlock K H j x = 0 := by
        ext T
        rw [restrictBlock_apply]
        have hn : (⟨j,T⟩ : JointConfig K H) ≠ ⟨i,S⟩ := fun h => hj (congrArg Sigma.fst h)
        simp [x,EuclideanSpace.single_apply,hn,Ne.symm hn]
      rw [hz,map_zero]
    · simp

theorem sector_generator_jointRange (i : I) (S : ExteriorRows (K i) (H i)) :
    exteriorSlater S ∈ LinearMap.range (jointSynthesis K H) := by
  rw [jointSynthesis_range]
  exact Submodule.subset_span ⟨⟨i,S⟩,rfl⟩

end FQHEResearch.ChargedB09
