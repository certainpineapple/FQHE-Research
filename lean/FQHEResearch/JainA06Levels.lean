import FQHEResearch.JainA06Local
import FQHEResearch.JainA06Terms

/-! §13. Local equivalence applies to all spectator coefficients.
The hypotheses for a given body order come from the preceding orders. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation

variable {N k p M : ℕ} {f : FluxSpace N M}

def Level (p k : ℕ) (x : H N M) : Prop :=
  ∀ S : Finset (Fin (N+1)), S.card = k+1 →
    x ∈ highRelativeSpan S (cutoff p (k+1))

def Prefix (p k : ℕ) (x : H N M) : Prop :=
  ∀ j, 1 ≤ j → j < k → j ≤ 4 → Level p j x

theorem prefix_slice (hs : Statistics p f.val)
    (hp : Prefix p k (physicalEquiv N M f))
    {J : Type*} [Fintype J] (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (v : J → Fin (M+1)) :
    Before p (slice e v f).val := by
  refine ⟨slice_stats e v hs,?_⟩
  intro S hl hu h5 o ho
  let j := S.card - 1
  have hj : S.card = j+1 := by unfold j; omega
  have h := hp j (by omega) (by omega) (by omega)
    (S.map (inside e)) ((Finset.card_map _).trans hj)
  have ht := slice_high e S v _ _ h
  rw [sliceH_apply,← hj,high_relative_iff S _ _ o ho] at ht
  exact ht

theorem level_iff {I : Type} (Q : I → Direction k M) (hs : Statistics p f.val)
    (hp : Prefix p k (physicalEquiv N M f))
    (hlocal : ∀ g : FluxSpace k M, Before p g.val →
      ((∀ i, Pass (Q i) (physicalEquiv k M g)) ↔
       physicalEquiv k M g ∈ highRelativeSpan Finset.univ (cutoff p (k+1)))) :
    (∀ i, Satisfies (Q i) (physicalEquiv N M f)) ↔
      Level p k (physicalEquiv N M f) := by
  have he (S : Finset (Fin (N+1))) (h : S.card = k+1) :
      physicalEquiv N M f ∈ highRelativeSpan S (cutoff p (k+1)) ↔
      ∀ v, ∀ i, Pass (Q i) (sliceH (frame S h) v (physicalEquiv N M f)) := by
    have ht := slice_high_iff (frame S h) Finset.univ (cutoff p (k+1))
      (physicalEquiv N M f)
    rw [frame_set] at ht
    rw [ht]
    apply forall_congr'
    intro v
    rw [sliceH_apply]
    exact (hlocal _ (prefix_slice hs hp (frame S h) v)).symm
  constructor
  · intro h S hS
    exact (he S hS).mpr (fun v i => (subset_zero_iff _ _ _).mp (h i S) hS v)
  · intro h i S
    rw [subset_zero_iff]
    exact fun hS v => (he S hS).mp (h S hS) v i

theorem pair_level (hs : Statistics p f.val) :
    (∀ i, Satisfies (pairDirection M p i) (physicalEquiv N M f)) ↔
      Level p 1 (physicalEquiv N M f) :=
  level_iff _ hs (by intro j hj hj'; omega) pair_high_iff

theorem column_level (hs : Statistics p f.val) (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4)
    (h : Prefix p k (physicalEquiv N M f)) :
    Satisfies (singleColumn M hp hl hu) (physicalEquiv N M f) ↔
      Level p k (physicalEquiv N M f) := by
  simpa only [forall_const] using level_iff (fun _ : Unit => singleColumn M hp hl hu) hs h
    (fun g hg => by simpa only [forall_const] using column_high_iff hp hl hu g hg)

theorem levels_H0 (p : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace N M) :
    H0 p g (physicalEquiv N M f) = 0 ↔ Prefix p 5 (physicalEquiv N M f) := by
  rw [H0_relative_iff p g hg]
  constructor
  · intro h j hj _ hu S hS
    have ha : S ∈ activeClusters N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [high_relative_iff S _ _ o ho,← hS]
    exact h S ha o ho
  · intro h S hS o ho
    have hx := (Finset.mem_filter.mp hS).2
    have he : S.card = S.card-1+1 := by omega
    have ht := h (S.card-1) (by omega) (by omega) (by omega) S he
    rwa [← he,high_relative_iff S _ _ o ho] at ht

end FQHEResearch.JainA06
