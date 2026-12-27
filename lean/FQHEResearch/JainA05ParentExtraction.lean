import FQHEResearch.JainA05ParentLabels
import FQHEResearch.JainA05ParentTensor
import FQHEResearch.JainA05SixParent
import FQHEResearch.JainA06ShellSlices

/-! Paper I, §8. In the actual A01 sum each spectator coefficient
sees exactly the same physical block. This holds on the entire tensor
product before restriction to the exchange sector. -/

namespace FQHEResearch.JainA05ParentExtraction
open JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalH0 JainA01OriginalHamiltonian
open JainA05ParentTensor JainA05ParentLabels JainA05SixParent JainA05ParentBlocks
open JainA05Uniform JainA05Rotation JainA05LocalAction JainA06
open JainA05RankStability.Exterior

variable {n j u M : ℕ} {I : Type} [Fintype I]

theorem local_matrix (e : Fin (n+1) ≃ Fin (j+1) ⊕ I) (p : ℕ)
    (g : ℕ → ℝ) (g6 : ℝ) (h : 1 ≤ j) (ht : j+1 ≤ 6)
    (v : I → Fin (M+1)) (x : H n M) :
    sliceH e v (parentTerms p g g6 (Finset.univ.map (inside e)) x) =
      localTerm p M g g6 j (sliceH e v x) := by
  by_cases hj : j = 5
  · subst j
    have hs : Finset.univ.map (inside e) ∉ activeClusters n := by simp [activeClusters]
    rw [parentTerms,if_neg hs,zero_add,six_frame,LinearMap.smul_apply,map_smul,
      ← slice_projector,localTerm,dif_pos rfl]
    rfl
  · have hs : Finset.univ.map (inside e) ∈ activeClusters n := by
      simp [activeClusters]; omega
    have hn : (Finset.univ.map (inside e)).card ≠ 6 := by
      simp; omega
    rw [parentTerms,if_pos hs,QAt,dif_neg hn,smul_zero,add_zero,
      LinearMap.smul_apply,map_smul,← slice_low_project,localTerm,dif_neg hj,
      LinearMap.smul_apply,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def flip (e : Split n u j) : Fin (n+1) ≃ Fin (j+1) ⊕ Fin (u+1) :=
  e.trans (Equiv.sumComm _ _)

theorem flip_set (e : Split n u j) : Finset.univ.map (inside (flip e)) = insideSet e := by
  rw [insideSet,Finset.map_eq_image]
  rfl

theorem slice_coefficient (e : Split n u j) (d : Exp u) (f : FluxSpace n M) :
    restrictFlux e d f = ∑ v : Fin (u+1) → Fin (M+1),
      MvPolynomial.coeff d (configMonomial v) • JainA06.slice (flip e) v f := by
  have h := coefficient_from_slices (flip e) (Equiv.refl _) d f
  have he : outsideFirst (flip e) (Equiv.refl _) = e := by
    ext i
    simp [outsideFirst,flip]
  rw [he] at h
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact h

end FQHEResearch.JainA05ParentExtraction
