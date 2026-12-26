import FQHEResearch.JainA02RelativeIdeal

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch

/-- True invertible coordinate shear: X_o is the common center,
X_i for other particles in the cluster is an independent offset.
All spectator coordinates are unchanged. -/
noncomputable def centerMap {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) :
    P N→+*P N :=
  MvPolynomial.eval₂Hom C (fun i=>if i∈S ∧ i≠o then X o+X i else X i)

noncomputable def uncenterMap {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) :
    P N→+*P N :=
  MvPolynomial.eval₂Hom C (fun i=>if i∈S ∧ i≠o then X i-X o else X i)

theorem center_X {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) :
    centerMap S o (X i)=if i∈S ∧ i≠o then X o+X i else X i := by simp [centerMap]

theorem uncenter_X {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) :
    uncenterMap S o (X i)=if i∈S ∧ i≠o then X i-X o else X i := by simp [uncenterMap]

theorem center_C {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (c : ℂ) :
    centerMap S o (C c)=C c := by simp [centerMap]

theorem uncenter_C {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (c : ℂ) :
    uncenterMap S o (C c)=C c := by simp [uncenterMap]

theorem center_inverse {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (f : P N) :
    uncenterMap S o (centerMap S o f)=f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => rw [center_C,uncenter_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,center_X]
    by_cases hi : i∈S ∧ i≠o
    · simp [hi,uncenter_X] <;> ring
    · simp [hi,uncenter_X]

theorem uncenter_inverse {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (f : P N) :
    centerMap S o (uncenterMap S o f)=f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => rw [uncenter_C,center_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,uncenter_X]
    by_cases hi : i∈S ∧ i≠o
    · simp [hi,center_X] <;> ring
    · simp [hi,center_X]

theorem center_injective {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) :
    Function.Injective (centerMap S o) := by
  intro f g h
  simpa only [center_inverse] using congrArg (uncenterMap S o) h

theorem center_diff {N : ℕ} (S : Finset (Fin (N+1))) (o i : Fin (N+1)) (hi : i∈S) :
    centerMap S o (diff o i)=if i=o then 0 else X i := by
  unfold diff
  rw [map_sub,center_X,center_X]
  by_cases h : i=o <;> simp [h,hi] <;> ring

/-- The cluster-raising vector field on X_i equals 1 exactly
for cluster indices, including the anchor, and zero otherwise. -/
theorem vector_X_all {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (i : Fin (N+1)) :
    vectorField S a (X i : P N)=if i∈S then X i^a else 0 := by
  classical
  by_cases h : i∈S
  · rw [if_pos h,vector_X S a i h]
  · rw [if_neg h]
    unfold vectorField
    apply Finset.sum_eq_zero
    intro j hj
    have hne : i≠j := fun he=>h (he ▸ hj)
    simp [chargedPartial_X,hne]

/-- Actual chain rule: the anchor derivative after the shear
is exactly the simultaneous cluster raising derivative before
the shear. Thus a highest-weight polynomial is independent of
the common center, a fact not assumed in the vanishing argument. -/
theorem center_anchor_derivative {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (f : P N) :
    chargedPartial o (centerMap S o f)=centerMap S o (vectorField S 0 f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [center_C,vectorField,chargedPartial_C]
  | add f g hf hg => simp [map_add,chargedPartial_add,vector_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,chargedPartial_mul,hf,vector_mul,map_add,map_mul,map_mul,center_X,vector_X_all]
    by_cases hi : i∈S
    · by_cases hio : i=o
      · subst i
        simp [ho,chargedPartial_X]
      · simp [hi,hio,chargedPartial_add,chargedPartial_X] <;> ring
    · have hio : i≠o := fun h=>hi (h.symm ▸ ho)
      simp [hi,hio,chargedPartial_X]

/-- Euler vector field commutes with the homogeneous linear
cluster coordinate shear; the total relative plus anchor
degree remains the true cluster angular momentum deficit. -/
theorem center_euler {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (f : P N) :
    vectorField S 1 (centerMap S o f)=centerMap S o (vectorField S 1 f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [center_C,vectorField,chargedPartial_C]
  | add f g hf hg => simp [map_add,vector_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,vector_mul,hf,vector_mul,map_add,map_mul,map_mul,center_X,vector_X_all]
    by_cases hi : i∈S
    · by_cases hio : i=o
      · subst i
        simp [ho,vector_X_all,center_X]
      · simp [hi,hio,ho,vector_add,vector_X_all,center_X]
    · simp [hi,vector_X_all,center_X]

/-- Common-center independence and cluster degree eigenvalue
for an actual highest-weight state. The remaining coefficient
lemma converts these two genuine identities into exact
relative order m. -/
theorem centered_highest_weight {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (m : ℕ) (f : P N)
    (hR : clusterRaise S f=0)
    (hE : vectorField S 1 f=C (m:ℂ)*f) :
    chargedPartial o (centerMap S o f)=0 ∧
    vectorField S 1 (centerMap S o f)=C (m:ℂ)*centerMap S o f := by
  constructor
  · rw [center_anchor_derivative S o ho]
    change vectorField S 0 f=0 at hR
    rw [hR,map_zero]
  · rw [center_euler S o ho,hE,map_mul,center_C]

end FQHEResearch.JainA02CenteredCoordinates
