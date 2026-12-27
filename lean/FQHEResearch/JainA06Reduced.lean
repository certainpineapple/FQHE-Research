import FQHEResearch.JainA06Levels

/-! Paper I, §13. The reduced list and equality of the physical
kernels for all particle numbers, all fluxes and positive couplings. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA01OriginalHamiltonian

abbrev Index (p : ℕ) := PairIndex p ⊕ Fin 4

variable {N p M : ℕ}

noncomputable def reduced (hp : 1 ≤ p) (M : ℕ) : Index p → Term M :=
  Sum.elim (fun i => ⟨1,pairDirection M p i⟩)
    ![⟨2,singleColumn M hp (by decide) (by decide)⟩,
      ⟨3,singleColumn M hp (by decide) (by decide)⟩,
      ⟨4,singleColumn M hp (by decide) (by decide)⟩,
      ⟨5,sixDirection p M⟩]

theorem reduced_count (p : ℕ) : Fintype.card (Index p) = (p-1)/2 + 4 := by
  simp [Index,PairIndex]

theorem reduced_iff (hp : 1 ≤ p) (x : H N M) :
    Kernel (reduced hp M) x ↔
    (∀ i, Satisfies (pairDirection M p i) x) ∧
    Satisfies (singleColumn M hp (k:=2) (by decide) (by decide)) x ∧
    Satisfies (singleColumn M hp (k:=3) (by decide) (by decide)) x ∧
    Satisfies (singleColumn M hp (k:=4) (by decide) (by decide)) x ∧
    Satisfies (sixDirection p M) x := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),h (.inr 0),h (.inr 1),h (.inr 2),h (.inr 3)⟩
  · rintro ⟨h2,h3,h4,h5,h6⟩ (i|i)
    · exact h2 i
    · fin_cases i
      · exact h3
      · exact h4
      · exact h5
      · exact h6

theorem start_prefix {x : H N M} (h : Level p 1 x) : Prefix p 2 x := by
  intro j hl hu _
  rwa [show j = 1 by omega]

theorem next_prefix {x : H N M} {k : ℕ} (h : Prefix p k x) (ht : Level p k x) :
    Prefix p (k+1) x := by
  intro j hl hu h4
  rcases Nat.lt_succ_iff.mp hu |>.lt_or_eq with hj|rfl
  · exact h j hl hj h4
  · exact ht

theorem reduced_levels (hp : 1 ≤ p) (f : FluxSpace N M) (hs : Statistics p f.val) :
    Kernel (reduced hp M) (physicalEquiv N M f) ↔
    Prefix p 5 (physicalEquiv N M f) ∧ Satisfies (sixDirection p M) (physicalEquiv N M f) := by
  rw [reduced_iff,pair_level hs]
  constructor
  · rintro ⟨h2,h3,h4,h5,h6⟩
    have a := start_prefix h2
    have b := next_prefix a ((column_level hs hp (by decide) (by decide) a).mp h3)
    have c := next_prefix b ((column_level hs hp (by decide) (by decide) b).mp h4)
    exact ⟨next_prefix c ((column_level hs hp (by decide) (by decide) c).mp h5),h6⟩
  · rintro ⟨h,h6⟩
    have hx (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 4) :
        Satisfies (singleColumn M hp hl hu) (physicalEquiv N M f) :=
      (column_level hs hp hl hu (fun j a b c => h j a (by omega) c)).mpr (h k (by omega) (by omega) hu)
    exact ⟨h 1 (by decide) (by decide) (by decide),hx 2 (by decide) (by decide),
      hx 3 (by decide) (by decide),hx 4 (by decide) (by decide),h6⟩

theorem original_levels (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (h6 : 0 < g6) (f : FluxSpace N M) :
    originalH p g g6 (physicalEquiv N M f) = 0 ↔
    Prefix p 5 (physicalEquiv N M f) ∧ Satisfies (sixDirection p M) (physicalEquiv N M f) := by
  rw [originalH_zero_iff p g g6 hg h6,levels_H0 p g hg]
  simp only [Satisfies,six_subset_iff]

theorem reduced_equal_kernel (hp : 1 ≤ p) (g : ℕ → ℝ) (g6 : ℝ) (v : Index p → ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (h6 : 0 < g6) (hv : ∀ i, 0 < v i)
    (f : FluxSpace N M) (hs : Statistics p f.val) :
    hamiltonian (reduced hp M) v (physicalEquiv N M f) = 0 ↔
    originalH p g g6 (physicalEquiv N M f) = 0 := by
  rw [hamiltonian_zero_iff _ v hv,reduced_levels hp f hs,original_levels p g g6 hg h6]

end FQHEResearch.JainA06
