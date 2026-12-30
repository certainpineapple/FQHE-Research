import FQHEResearch.JainA07Resolution
import FQHEResearch.JainA06Terms

/-! Equation (82). Contact forms and the orthogonal projectors in
the physical Hamiltonian agree at every matrix entry, for any choice
of multiplets and any real coupling constants. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA06

variable {N k M : ℕ} (q : Direction k M) (S : Finset (Fin (N+1)))

noncomputable def subsetForm (f g : H N M) : ℝ → ℝ → ℂ :=
  if h : S.card = k+1 then contact (frame S h) q f g else fun _ _ => 0

theorem regular_subset (f g : H N M) : Regular (subsetForm q S f g) := by
  unfold subsetForm
  split
  · exact contact_regular _ _ _ _
  · exact ⟨fun _ => continuous_const,continuous_const⟩

theorem subset_resolution (f g : H N M) :
    sphere (subsetForm q S f g) = @inner ℂ _ _ f (onSubset q S g) := by
  by_cases h : S.card = k+1
  · rw [subsetForm,onSubset,dif_pos h,dif_pos h,contact_resolution]
  · simp [subsetForm,onSubset,h,sphere]

variable {I : Type} [Fintype I] (L : I → Term M) (V : I → ℝ)

noncomputable def density (f g : H N M) (x t : ℝ) : ℂ :=
  ∑ a : I × Finset (Fin (N+1)), (V a.1 : ℂ) * subsetForm (L a.1).dir a.2 f g x t

theorem hamiltonian_resolution (f g : H N M) :
    sphere (density L V f g) = @inner ℂ _ _ f (hamiltonian L V g) := by
  unfold density
  rw [sphere_sum (fun (a : I × Finset (Fin (N+1))) x t =>
    (V a.1 : ℂ) * subsetForm (L a.1).dir a.2 f g x t)
    (fun _ => (regular_subset _ _ _ _).const_mul _)]
  simp only [hamiltonian,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,
    sphere_const_mul,subset_resolution]

end FQHEResearch.JainA07