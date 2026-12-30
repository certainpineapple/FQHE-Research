import FQHEResearch.LaughlinE05Rank
import FQHEResearch.LaughlinE05Conditions

namespace FQHEResearch.LaughlinE05
open Module
noncomputable section

variable {r L B m : ℕ}

abbrev ModOld (r B : ℕ) := Module.Dual ℝ (State r B) ⧸ consequences r B r

def conditionClass (r B : ℕ) : Sym r →ₗ[ℝ] ModOld r B :=
  (consequences r B r).mkQ.comp (theta r B)

def actualNew (r B : ℕ) : Submodule ℝ (ModOld r B) :=
  ((relations r r (B+1)).restrictScalars ℝ).map (conditionClass r B)

theorem top_kernel (hr : 2 ≤ r) (hw : B+1 = L+r*(r-1)) (p : Sym r) :
    conditionClass r B p = 0 ↔ topMap r L p = 0 := by
  rw [conditionClass,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,theta_consequence (by omega),old,lower_eq_topExterior hr hw]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem top_independent_mod_old (hr : 2 ≤ r) (hw : B+1 = L+r*(r-1)) :
    LinearIndependent ℝ (fun i : Fin (L+1) => conditionClass r B (symG r r (L+i.val))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : conditionClass r B (∑ i, c i • symG r r (L+i.val)) = 0 := by
    simpa only [map_sum,map_smul] using hc
  rw [top_kernel hr hw,map_sum] at h
  apply Fintype.linearIndependent_iff.mp (newCondition_independent hr L) c
  simpa only [map_smul,newCondition] using h

theorem top_span_mod_old (hr : 2 ≤ r) (hw : B+1 = L+r*(r-1)) :
    actualNew r B = Submodule.span ℝ (Set.range
      (fun i : Fin (L+1) => conditionClass r B (symG r r (L+i.val)))) := by
  have he : firstIndex r (B+1) r = L := by unfold firstIndex; omega
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    change p ∈ relations r r (B+1) at hp
    rw [relations,he] at hp
    have hm : topMap r L p ∈ newSpace r L := ⟨p,hp,rfl⟩
    rw [newSpace_span hr] at hm
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    have hs : topMap r L (∑ i, c i • symG r r (L+i.val)) = topMap r L p := by
      simpa only [newCondition,map_sum,map_smul] using hc
    rw [← sub_eq_zero,← map_sub,← top_kernel hr hw,map_sub,sub_eq_zero] at hs
    rw [← hs,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨symG r r (L+i.val),?_,rfl⟩
    change _ ∈ relations r r (B+1)
    rw [relations,he]
    exact mem_tail _ (by omega)

/-- Dimension of the new annihilation conditions in the actual dual
of the alternating state space, modulo lower-body consequences. -/
theorem top_rank (hr : 2 ≤ r) (hw : r*(r-1) ≤ B+1) :
    finrank ℝ (actualNew r B) = B+1-r*(r-1)+1 := by
  have he : B+1 = B+1-r*(r-1)+r*(r-1) := (Nat.sub_add_cancel hw).symm
  rw [top_span_mod_old hr he,finrank_span_eq_card (top_independent_mod_old hr he),
    Fintype.card_fin]

end
end FQHEResearch.LaughlinE05
