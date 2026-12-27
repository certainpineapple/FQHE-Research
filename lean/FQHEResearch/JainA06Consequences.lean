import FQHEResearch.JainA06ShellFamily

/-! §13. The ideal conditions before the six-body term, and the
unique densest mode of the reduced Hamiltonian at each closed shell. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA01OriginalBoundary

variable {p n M : ℕ}

theorem column_relative_iff (hp : 1 ≤ p) (f : FluxSpace n M) (hs : Statistics p f.val) :
    ((∀ i, Satisfies (pairDirection M p i) (physicalEquiv n M f)) ∧
      Satisfies (singleColumn M hp (k:=2) (by decide) (by decide)) (physicalEquiv n M f) ∧
      Satisfies (singleColumn M hp (k:=3) (by decide) (by decide)) (physicalEquiv n M f) ∧
      Satisfies (singleColumn M hp (k:=4) (by decide) (by decide)) (physicalEquiv n M f)) ↔
      ∀ S ∈ activeClusters n, ∀ o ∈ S, f.val ∈ relativeIdeal o S (cutoff p S.card) := by
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  rw [← H0_relative_iff p g hg,levels_H0 p g hg,pair_level hs]
  constructor
  · rintro ⟨h2,h3,h4,h5⟩
    have a := start_prefix h2
    have b := next_prefix a ((column_level hs hp (by decide) (by decide) a).mp h3)
    have c := next_prefix b ((column_level hs hp (by decide) (by decide) b).mp h4)
    exact next_prefix c ((column_level hs hp (by decide) (by decide) c).mp h5)
  · intro h
    have hx (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 4) :
        Satisfies (singleColumn M hp hl hu) (physicalEquiv n M f) :=
      (column_level hs hp hl hu (fun j a b c => h j a (by omega) c)).mpr
        (h k (by omega) (by omega) hu)
    exact ⟨h 1 (by decide) (by decide) (by decide),hx 2 (by decide) (by decide),
      hx 3 (by decide) (by decide),hx 4 (by decide) (by decide)⟩

theorem reduced_relative_iff (hp : 1 ≤ p) (v : Index p → ℝ) (hv : ∀ i, 0 < v i)
    (f : FluxSpace n M) (hs : Statistics p f.val) :
    hamiltonian (reduced hp M) v (physicalEquiv n M f) = 0 ↔
      (∀ S ∈ activeClusters n, ∀ o ∈ S, f.val ∈ relativeIdeal o S (cutoff p S.card)) ∧
      ∀ S : Finset (Fin (n+1)), QAt p S (physicalEquiv n M f) = 0 := by
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  rw [reduced_equal_kernel hp g 1 v hg one_pos hv f hs,
    originalH_zero_iff p g 1 hg one_pos,H0_relative_iff p g hg]

theorem reduced_closed_shell (hp : 1 ≤ p) (s : ℕ) (v : Index p → ℝ) (hv : ∀ i, 0 < v i)
    (f : FluxSpace (size s) (cap p s)) (hs : Statistics p f.val) :
    hamiltonian (reduced hp (cap p s)) v (physicalEquiv _ _ f) = 0 ↔
      ∃ a : ℂ, f.val = a • native p s := by
  rw [hamiltonian_zero_iff _ _ hv,reduced_levels hp f hs,← target_shell hp s f hs]
  rfl

theorem reduced_lower_flux (hp : 1 ≤ p) (s : ℕ) (hm : M < cap p s)
    (v : Index p → ℝ) (hv : ∀ i, 0 < v i)
    (f : FluxSpace (size s) M) (hs : Statistics p f.val)
    (hz : hamiltonian (reduced hp M) v (physicalEquiv _ _ f) = 0) : f = 0 := by
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  rw [reduced_equal_kernel hp g 1 v hg one_pos hv f hs] at hz
  cases s with
  | zero => exact originalH_four_lower_flux p M hp hm g 1 hg f hs hz
  | succ t => exact originalH_lower_flux t p M hp hm g 1 hg one_pos f hs hz


end FQHEResearch.JainA06
