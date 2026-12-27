import FQHEResearch.JainA05BodySum
import FQHEResearch.JainA05SixCutoff

/-! Paper I, §8. The upper side of the uniform cutoff threshold
is realized by the concrete parent of Eq. (24). -/

open scoped BigOperators
namespace FQHEResearch.JainA05SixParent
open FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA05BodySum
open FQHEResearch.JainA05SixCutoff
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA01OriginalHamiltonian

variable {m M T : ℕ}

noncomputable def parentTerms (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) : Terms m M := fun S =>
  (if S ∈ activeClusters m then (g S.card : ℂ) • lowProjector S (cutoff p S.card) else 0) +
    (g6 : ℂ) • QAt p S

theorem parent_cutoff (p : ℕ) (hT : 15*p+3 ≤ T) (g : ℕ → ℝ) (g6 : ℝ) :
    CommonCutoff 6 T (parentTerms (m:=m) (M:=M) p g g6) := by
  intro S _ x hx
  have hq := ((QAt_truncated S p hT).smul (g6 : ℂ)) x hx
  rw [parentTerms,LinearMap.add_apply,hq,add_zero]
  split
  · rename_i h
    exact ((penalty_truncated S h p hT).smul _) x hx
  · rfl

theorem parent_eq (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) :
    interaction 6 0 (parentTerms (m:=m) (M:=M) p g g6) = originalH p g g6 := by
  have hact : (bodySets m 6).filter (fun S => S ∈ activeClusters m) = activeClusters m := by
    ext S
    simp only [Finset.mem_filter,body_mem,activeClusters,Finset.mem_univ,true_and]
    omega
  simp only [interaction,parentTerms,zero_smul,zero_add,Finset.sum_add_distrib,
    ← Finset.sum_filter,hact,originalH,H0]
  congr 1
  apply Finset.sum_subset (Finset.subset_univ _)
  intro S _ hS
  have hn : S.card ≠ 6 := by rw [body_mem] at hS; omega
  rw [QAt,dif_neg hn,smul_zero]

/-- A single family, with the same cutoff in every body order, singles
out the fully projected state at zero energy for all N = 2(k+3). -/
theorem original_six_suffices (k p : ℕ) (hp : 1 ≤ p) (hT : 15*p+3 ≤ T)
    (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    let A : Terms (N k) (flux k p) := parentTerms p g g6
    CommonCutoff 6 T A ∧ interaction 6 0 A = originalH p g g6 ∧
    ∀ f : FluxSpace (N k) (flux k p), Statistics p f.val →
      (interaction 6 0 A (physicalEquiv _ _ f) = 0 ↔ ∃ a : ℂ, f.val = a • physicalNative k p) := by
  refine ⟨parent_cutoff p hT g g6,parent_eq p g g6,?_⟩
  intro f hstat
  dsimp only
  rw [parent_eq]
  exact original_Eq31 k p hp g g6 hg hg6 f hstat

end FQHEResearch.JainA05SixParent
