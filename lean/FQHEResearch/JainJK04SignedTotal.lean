import FQHEResearch.JainJK04SignedLift
import FQHEResearch.JainJK04Reduced

open scoped BigOperators
namespace FQHEResearch.JainJK04SignedTotal
open JainA06 JainA07 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA02PhysicalH0 JainJK02NormalizedMultiplet JainJK04SignedLift

abbrev LocalFamily (M : ℕ) := (j : ℕ)→H j M→ₗ[ℂ]H j M

variable {M N p : ℕ}

/-- The net operator of each body size is fixed at the given flux.
The constant (including any rotational scalar on one electron)
has already been subtracted. Each unordered group occurs once. -/
noncomputable def localOnSubset (A : LocalFamily M) (j : ℕ)
    (S : Finset (Fin (N+1))) : H N M→ₗ[ℂ]H N M :=
  if h:S.card=j+1 then liftLocal (frame S h) (A j) else 0

noncomputable def sizeAction (A : LocalFamily M) (j : ℕ) :
    H N M→ₗ[ℂ]H N M := ∑ S : Finset (Fin (N+1)),localOnSubset A j S

noncomputable def totalAction (A : LocalFamily M) : H N M→ₗ[ℂ]H N M :=
  ∑ j∈Finset.Icc 1 N,sizeAction A j

def TargetAt (p : ℕ) (t : ℂ) (x : H N M) : Prop :=
  Prefix p 5 x ∧ Satisfies (directionAt p M t) x

/-- Only signed total-kernel equality is required; neither the
individual operators nor their expectation values are assumed
positive. The local operators are the same for all sizes. -/
def SignedMatches (p : ℕ) (t : ℂ) (A : LocalFamily M) : Prop :=
  ∀ n,1≤n→n≤5→∀ f : FluxSpace n M,Statistics p f.val→
    (totalAction A (physicalEquiv n M f)=0 ↔ TargetAt p t (physicalEquiv n M f))

theorem target_before (t : ℂ) {f : FluxSpace N M} (hs : Statistics p f.val)
    (h : TargetAt p t (physicalEquiv N M f)) : Before p f.val := by
  refine ⟨hs,?_⟩
  intro S hl hu h5 o ho
  have hS : S.card=S.card-1+1:=by omega
  have he:=h.1 (S.card-1) (by omega) (by omega) (by omega) S hS
  rw [high_relative_iff S _ f o ho,← hS] at he
  exact he

theorem proper_targetAt (t : ℂ) {f : FluxSpace N M} (hb : Before p f.val)
    {j : ℕ} (hj : j<N) (hN : N≤5) {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin (j+1)⊕J) (v : J→Fin (M+1)) :
    TargetAt p t (physicalEquiv j M (slice e v f)) := by
  exact ⟨(proper_slice_target hb hj hN e v).1,satisfies_absent _ _ (by omega)⟩

theorem sizeAction_zero (A : LocalFamily M) (j : ℕ) (x : H N M)
    (h : ∀ (S : Finset (Fin (N+1))) (hs : S.card=j+1),
      ∀ v,A j (sliceH (frame S hs) v x)=0) :
    sizeAction A j x=0 := by
  unfold sizeAction
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro S _
  unfold localOnSubset
  split
  · rename_i hs
    exact (liftLocal_zero_iff _ _ _).mpr (h S hs)
  · rfl

theorem sizeAction_full_iff (A : LocalFamily M) {f : FluxSpace N M}
    (hs : Statistics p f.val) : sizeAction A N (physicalEquiv N M f)=0 ↔
      A N (physicalEquiv N M f)=0 := by
  classical
  unfold sizeAction
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · unfold localOnSubset
    rw [dif_pos (by simp : (Finset.univ : Finset (Fin (N+1))).card=N+1)]
    exact liftLocal_full_iff _ _ f hs
  · intro S _ hS
    have hne : S.card≠N+1:=by
      intro h
      exact hS (Finset.eq_univ_of_card S (by simpa using h))
    simp [localOnSubset,hne]

theorem total_eq_full (A : LocalFamily M) (hN : 1≤N) (x : H N M)
    (h : ∀ j,1≤j→j<N→sizeAction A j x=0) :
    totalAction A x=sizeAction A N x := by
  unfold totalAction
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_single_of_mem N (Finset.mem_Icc.mpr ⟨hN,le_rfl⟩)
  intro j hj hne
  exact h j (Finset.mem_Icc.mp hj).1 (lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hne)

end FQHEResearch.JainJK04SignedTotal
