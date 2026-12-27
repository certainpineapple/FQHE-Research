import FQHEResearch.JainA05ParentExtraction
import FQHEResearch.JainA05SixExistence

/-! Paper I, §8. The very same operator that achieves a simple
eigenvalue satisfies the uniformity assumptions of the lower bound. -/

namespace FQHEResearch.JainA05ParentUniform
open JainA02PhysicalHilbert JainA02FluxBasis JainA02OriginalEq13
open JainA01OriginalHamiltonian JainA05ParentExtraction JainA05ParentBlocks
open JainA05Uniform JainA05Rotation JainA05LocalAction JainA06
open JainA05RankStability.Exterior JainA05SixParent JainA05SixExistence
open JainA05BodySum JainA05Eigenspace

variable {n j u M p T : ℕ}

theorem parent_coefficient (e : Split n u j) (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ)
    (hj : 1 ≤ j) (hu : j+1 ≤ 6) (f : FluxSpace n M) (d : Exp u) :
    coefficient e d (wave n M (parentTerms p g g6 (insideSet e) (physicalEquiv _ _ f))) =
      (parentBlocks p M g g6 j (restrictFlux e d f)).val := by
  let E := JainA05ParentExtraction.flip e
  let y := parentTerms p g g6 (insideSet e) (physicalEquiv _ _ f)
  let a := (physicalEquiv n M).symm y
  have hs (v : Fin (u+1) → Fin (M+1)) :
      JainA06.slice E v a = parentBlocks p M g g6 j (JainA06.slice E v f) := by
    apply (physicalEquiv j M).injective
    rw [← sliceH_apply,parentBlocks,phys_pull,← sliceH_apply,← local_matrix E p g g6 hj hu]
    unfold a
    rw [LinearEquiv.apply_symm_apply,show Finset.univ.map (inside E) = insideSet e from flip_set e]
  change (restrictFlux e d a).val = _
  apply congrArg Subtype.val
  rw [slice_coefficient,slice_coefficient,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,hs v]

theorem parent_uniform (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) (ht : 15*p+3 ≤ T) :
    Uniform p 6 T (parentTerms (m:=n) (M:=M) p g g6) (parentBlocks p M g g6) where
  rotational j _ _ := block_rotation _ _ _ _ j
  cutoff := block_cutoff _ _ _ _ ht
  local_action e hj hu f _ d := parent_coefficient e p g g6 hj hu f d

theorem uniform_suffices (k p : ℕ) (hp : 1 ≤ p) (ht : 15*p+3 ≤ T) :
    ∃ (B : Terms (N k) (flux k p)) (A : Blocks (flux k p)),
      Uniform p 6 T B A ∧ CommonCutoff 6 T B ∧
      interaction 6 0 B = originalH p (fun _ => 1) 1 ∧
      sector p (interaction 6 0 B) 0 = Submodule.span ℂ {target k p hp} ∧
      Module.finrank ℂ (sector p (interaction 6 0 B) 0) = 1 := by
  let g : ℕ → ℝ := fun _ => 1
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  have hs := parent_line k p hp ht g 1 hg one_pos
  refine ⟨parentTerms p g 1,parentBlocks p _ g 1,parent_uniform p g 1 ht,
    parent_cutoff p ht g 1,parent_eq p g 1,hs,?_⟩
  rw [hs,finrank_span_singleton (target_ne k p hp)]

end FQHEResearch.JainA05ParentUniform
