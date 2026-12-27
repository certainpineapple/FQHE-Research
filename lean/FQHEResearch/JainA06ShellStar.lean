import FQHEResearch.JainA06ShellTrial
import FQHEResearch.JainA06ShellTriple

/-! §14. At six particles the symmetrized 4+2 product has spin
two. The other witness is a singlet outside the native line. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA02OriginalSinglet

def starEdges : Edges 5 8 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,5)]

set_option maxHeartbeats 2000000 in
theorem star_counts (T : Finset (Fin 6)) :
    (T.card = 3 → 2 ≤ internal starEdges T) ∧
    (T.card = 4 → 6 ≤ internal starEdges T) := by
  rw [← indicator_card T]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [internal,starEdges,Fin.sum_univ_succ]
  by_cases h0 : 0 ∈ T <;> by_cases h1 : 1 ∈ T <;> by_cases h2 : 2 ∈ T <;>
    by_cases h3 : 3 ∈ T <;> by_cases h4 : 4 ∈ T <;> by_cases h5 : 5 ∈ T <;>
    simp [h0,h1,h2,h3,h4,h5]

variable {p : ℕ}

theorem six_singlet (hp : 1 ≤ p) {f : FluxSpace 5 (flux 0 p)} (hf : f.val ∈ K 5 p) :
    physicalEquiv 5 _ f ∈ peakSpace Finset.univ (15*p+3) := by
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → (0:ℝ) < 1 := fun _ _ _ => one_pos
  have hh := (K_physical p (fun _ => 1) hg f).mp hf
  obtain ⟨hr,hz,_⟩ := original_zero_modes_singlet 0 p hp _ hg f hh.1 hh.2
  have hw : weightAt (N:=5) (flux 0 p) Finset.univ (15*p+3) = 0 := by
    have he : flux 0 p = 5*p+1 := by norm_num [flux]; omega
    simp [weightAt,he]
    ring
  rw [peak_flux_iff,hw,zero_smul]
  exact ⟨hr,hz⟩

theorem star_witness (hp : 1 ≤ p) :
    ∃ f : FluxSpace 5 (flux 0 p), Trial p 4 (15*p+1) f ∧
      ¬ Target p (physicalEquiv _ _ f) := by
  obtain ⟨f,hf⟩ := graph_trial (M:=flux 0 p) (m:=15*p+1) (j:=4) hp (by decide)
    starEdges 6 (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (by norm_num [flux]; omega) (by norm_num [Nat.choose]; omega)
    (fun _ => graph_clusters _ 3 2 (fun T => (star_counts T).1))
    (fun _ => graph_clusters _ 4 6 (fun T => (star_counts T).2))
  refine ⟨f,hf,?_⟩
  intro ht
  have hs := six_singlet hp ((K_levels p f).mpr ⟨hf.stats,ht.1⟩)
  have h1 := (weight_grade f).mp ((peak_flux_iff _).mp hf.peak).2
  have h2 := (weight_grade f).mp ((peak_flux_iff _).mp hs).2
  have := h1.inj_right h2 hf.nonzero
  omega

theorem singlet_witness (hp : 1 ≤ p) :
    ∃ f : FluxSpace 5 (flux 0 p), Trial p 4 (15*p+3) f ∧
      ¬ Target p (physicalEquiv _ _ f) := by
  obtain ⟨z,hz⟩ := another_mode hp 0
  let f := ZtoFlux 0 p z
  have hk := member_K hp z
  obtain ⟨hs,hl⟩ := (K_levels p f).mp hk
  have hn : f.val ≠ 0 := fun he => hz ⟨0,he.trans (zero_smul ℂ _).symm⟩
  exact ⟨f,⟨hs,hn,six_singlet hp hk,fun j a b c => hl j a (by omega) c⟩,
    fun h => hz ((target_shell hp 1 f hs).mp h)⟩

end FQHEResearch.JainA06
