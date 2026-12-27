import FQHEResearch.ChargedB02QPGroupColumnEval

namespace FQHEResearch
open Matrix Equiv Equiv.Perm
open scoped BigOperators

/-- Actual occupied Slater row matrix in a finite label basis. A
coordinate value 1 selects that row, not an abstract assumed wedge. -/
noncomputable def chargedQPOccupiedMatrix {I : Type*} [DecidableEq I] {s : ℕ}
    (r : Fin s→I) : Matrix (Fin s) I ℂ := fun i j=>if r i=j then 1 else 0

theorem chargedQPOccupiedMatrix_apply {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}
    (r : Fin s→I) (F : Fin s→I→ℂ) (i j : Fin s) :
    (chargedQPOccupiedMatrix r*Matrix.of (fun (a : I) (k : Fin s)=>F k a)) i j=
      F j (r i) := by
  classical
  simp only [Matrix.mul_apply,chargedQPOccupiedMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single (r i)]
  · simp
  · intro k hk hne
    simp [Ne.symm hne]
  · simp

/-- Each nonzero coefficient of an occupied wedge uses exactly the
same high-row count as its occupied-row list. Proof from actual
determinant expansion: a surviving product must select the occupied
labels in a permutation, hence preserve the count. -/
theorem chargedQPOccupiedWedge_highCount {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ}
    (high : I→Bool) (r u : Fin s→I)
    (hne : chargedQPTupleHighCount high u≠chargedQPTupleHighCount high r) :
    chargedQPWedgeTensor (chargedQPOccupiedMatrix r) u=0 := by
  classical
  unfold chargedQPWedgeTensor
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hex : ∃ i : Fin s,r (σ i)≠u i := by
    by_contra h
    have he : ∀ i,r (σ i)=u i := by
      intro i
      by_contra hi
      exact h ⟨i,hi⟩
    apply hne
    unfold chargedQPTupleHighCount
    simp_rw [←he]
    exact Fintype.sum_equiv σ (fun i=>if high (r (σ i)) then (1:ℕ) else 0)
      (fun i=>if high (r i) then 1 else 0) (fun i=>rfl)
  obtain ⟨i,hi⟩ := hex
  have hp : (∏ i : Fin s,(chargedQPOccupiedMatrix r).submatrix id u (σ i) i)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [chargedQPOccupiedMatrix,Matrix.submatrix_apply,hi]
  rw [hp,smul_zero]

/-- Three-shell label space containing every lower Eq6 row and
every candidate high C monomial, in separate blocks. -/
abbrev ChargedQPLabel (c a : ℕ) := (Fin c⊕Fin c)⊕Fin a

def chargedQPLabelHigh {c a : ℕ} : ChargedQPLabel c a→Bool
  | Sum.inl _=>false
  | Sum.inr _=>true

/-- Actual occupied row order uses the same physical group column
equivalence, so reindexing rows and columns simultaneously introduces
no arbitrary determinant sign. All low rows are occupied, high rows
given by the chosen occupation tuple R. -/
def chargedQPGroupOccupiedLabels (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h a : ℕ)
    (R : Fin (k+h)→Fin a) : Fin (n+3*h+1)→ChargedQPLabel (c+h) a :=
  fun i=>match chargedQPGroupColumnCode n c k e h i with
    | Sum.inl j=>Sum.inl j
    | Sum.inr j=>Sum.inr (R j)

theorem chargedQPGroupOccupiedLabels_low (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h a : ℕ)
    (R : Fin (k+h)→Fin a) (j : Fin (c+h)⊕Fin (c+h)) :
    chargedQPGroupOccupiedLabels n c k e h a R
      (chargedQPGroupColumnDecode n c k e h (Sum.inl j))=Sum.inl j := by
  simp only [chargedQPGroupOccupiedLabels,chargedQPGroupColumnCodeDecode]

theorem chargedQPGroupOccupiedLabels_high (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h a : ℕ)
    (R : Fin (k+h)→Fin a) (j : Fin (k+h)) :
    chargedQPGroupOccupiedLabels n c k e h a R
      (chargedQPGroupColumnDecode n c k e h (Sum.inr j))=Sum.inr (R j) := by
  simp only [chargedQPGroupOccupiedLabels,chargedQPGroupColumnCodeDecode]

theorem chargedQPGroupOccupiedLabels_count (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h a : ℕ) (R : Fin (k+h)→Fin a) :
    chargedQPTupleHighCount chargedQPLabelHigh (chargedQPGroupOccupiedLabels n c k e h a R)=k+h := by
  classical
  let f := chargedQPGroupOccupiedLabels n c k e h a R
  let E := chargedQPGroupColumnEquiv n c k e h
  unfold chargedQPTupleHighCount
  change (∑ i : Fin (n+3*h+1),if chargedQPLabelHigh (f i) then (1:ℕ) else 0)=k+h
  have he : (∑ i : Fin (n+3*h+1),if chargedQPLabelHigh (f i) then (1:ℕ) else 0)=
      ∑ j : (Fin (c+h)⊕Fin (c+h))⊕Fin (k+h),if chargedQPLabelHigh (f (E.symm j)) then (1:ℕ) else 0 := by
    apply Fintype.sum_equiv E
    intro i
    rw [E.symm_apply_apply]
  rw [he,Fintype.sum_sum_type]
  change (∑ i : Fin (c+h)⊕Fin (c+h),if chargedQPLabelHigh
      (f (chargedQPGroupColumnDecode n c k e h (Sum.inl i))) then (1:ℕ) else 0)+
    (∑ i : Fin (k+h),if chargedQPLabelHigh
      (f (chargedQPGroupColumnDecode n c k e h (Sum.inr i))) then (1:ℕ) else 0)=k+h
  simp [f,chargedQPGroupOccupiedLabels_low,chargedQPGroupOccupiedLabels_high,chargedQPLabelHigh]

theorem chargedQPGroupOccupiedWedge_count (n c k : ℕ)
    (e : Fin (n+1)≃((Fin c⊕Fin c)⊕Fin k)) (h a : ℕ) (R : Fin (k+h)→Fin a)
    (u : Fin (n+3*h+1)→ChargedQPLabel (c+h) a)
    (hu : chargedQPTupleHighCount chargedQPLabelHigh u≠k+h) :
    chargedQPWedgeTensor (chargedQPOccupiedMatrix (chargedQPGroupOccupiedLabels n c k e h a R)) u=0 := by
  apply chargedQPOccupiedWedge_highCount chargedQPLabelHigh
  rw [chargedQPGroupOccupiedLabels_count]
  exact hu

end FQHEResearch
