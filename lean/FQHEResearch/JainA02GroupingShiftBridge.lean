import FQHEResearch.JainA02MaximalGrouping
import Mathlib.RingTheory.Localization.FractionRing
import FQHEResearch.FiniteMvPolynomialDomain

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupShift
open FQHEResearch.JainA02ShiftBinomialActual
open FQHEResearch.JainA02BinomialVanishing

abbrev RPoly (k s : ℕ) := MvPolynomial (Fin k⊕Fin s) ℂ
abbrev UnionBlock {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) :=
  {i : Fin k // g i=a∨g i=b}

theorem rpoly_noZeroDivisors (k s : ℕ) : NoZeroDivisors (RPoly k s) := by
  classical
  let E := MvPolynomial.renameEquiv ℂ (Fintype.equivFin (Fin k⊕Fin s))
  letI : NoZeroDivisors (MvPolynomial (Fin (Fintype.card (Fin k⊕Fin s))) ℂ) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  constructor
  intro P Q h
  have he := congrArg E h
  simp only [map_mul,map_zero] at he
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (E.injective (by simpa using h))
  · exact Or.inr (E.injective (by simpa using h))

/-- Actual common center expansion for union of the two
selected physical center groups. Coefficient ring retains all
spectators and grouped variables; offsets are independent. -/
noncomputable def centeredMap {k s : ℕ} (g : Fin k→Fin k) (a b : Fin k) :
    RPoly k s→+*MvPolynomial (UnionBlock g a b) (RPoly k s) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i=>match i with
      | Sum.inl j=>if h : g j=a∨g j=b then
          MvPolynomial.C (MvPolynomial.X (Sum.inl a))+MvPolynomial.X ⟨j,h⟩
        else MvPolynomial.C (MvPolynomial.X (Sum.inl (g j)))
      | Sum.inr j=>MvPolynomial.C (MvPolynomial.X (Sum.inr j)))

noncomputable def groupShift {k s : ℕ} (a b : Fin k) :
    RPoly k s→+*Polynomial (RPoly k s) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i=>if i=Sum.inl b then Polynomial.C (MvPolynomial.X (Sum.inl a))+Polynomial.X
      else Polynomial.C (MvPolynomial.X i))

/-- Extend a union-block permutation by identity on all other
physical centers. Then original center symmetry is inherited
by the actual centered polynomial. -/
noncomputable def extendPerm {k : ℕ} (g : Fin k→Fin k) (a b : Fin k)
    (σ : Equiv.Perm (UnionBlock g a b)) : Equiv.Perm (Fin k) :=
  let e := Equiv.sumCompl (fun i : Fin k=>g i=a∨g i=b)
  e.symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans e)

theorem extended_inside {k : ℕ} (g : Fin k→Fin k) (a b : Fin k)
    (σ : Equiv.Perm (UnionBlock g a b)) (i : UnionBlock g a b) :
    extendPerm g a b σ i.val=(σ i).val := by
  simp [extendPerm,Equiv.sumCompl_apply_symm_of_pos,i.prop]

theorem extended_outside {k : ℕ} (g : Fin k→Fin k) (a b : Fin k)
    (σ : Equiv.Perm (UnionBlock g a b)) (i : Fin k) (hi : ¬(g i=a∨g i=b)) :
    extendPerm g a b σ i=i := by
  simp [extendPerm,Equiv.sumCompl_apply_symm_of_neg,hi]

theorem center_covariance {k s : ℕ} (g : Fin k→Fin k) (a b : Fin k)
    (σ : Equiv.Perm (UnionBlock g a b)) (P : RPoly k s) :
    MvPolynomial.rename σ (centeredMap g a b P)=
      centeredMap g a b (MvPolynomial.rename (Sum.map (extendPerm g a b σ) id) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [centeredMap]
  | add F G hF hG => simp [map_add,hF,hG]
  | mul_X F i hF =>
    simp only [map_mul,hF]
    congr 1
    cases i with
    | inr i => simp [centeredMap]
    | inl i =>
      by_cases h : g i=a∨g i=b
      · have he := extended_inside g a b σ ⟨i,h⟩
        have hp := (σ ⟨i,h⟩).prop
        simp [centeredMap,h,he,hp,MvPolynomial.rename_X]
      · have he := extended_outside g a b σ i h
        simp [centeredMap,h,he]

theorem centered_symmetric {k s : ℕ} (g : Fin k→Fin k) (a b : Fin k)
    (P : RPoly k s)
    (hP : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P) :
    ∀ σ : Equiv.Perm (UnionBlock g a b),
      MvPolynomial.rename σ (centeredMap g a b P)=centeredMap g a b P := by
  intro σ
  rw [center_covariance,hP]

noncomputable def extendSubset {k : ℕ} {g : Fin k→Fin k} {a b : Fin k}
    (S : Finset (UnionBlock g a b)) : Finset (Fin k) :=
  S.map ⟨Subtype.val,Subtype.val_injective⟩

theorem extendSubset_mem {k : ℕ} {g : Fin k→Fin k} {a b : Fin k}
    (S : Finset (UnionBlock g a b)) (i : UnionBlock g a b) :
    i.val∈extendSubset S ↔ i∈S := by
  unfold extendSubset
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    have hj' : j=i:=Subtype.ext he
    simpa [hj'] using hj
  · intro hi
    exact Finset.mem_map.mpr ⟨i,hi,rfl⟩

theorem extendSubset_subset {k : ℕ} {g : Fin k→Fin k} {a b : Fin k}
    (S : Finset (UnionBlock g a b)) : extendSubset S⊆fiber g a∪fiber g b := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  simpa [fiber] using j.prop

/-- The genuine subset displacement specialization equals the
physical resplit restriction followed by displacement of group b.
No interpolation or unverified overlap of coefficient gauges. -/
theorem shift_resplit_exact {k s : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b)
    (S : Finset (UnionBlock g a b)) (P : RPoly k s) :
    selectShift S (centeredMap g a b P)=groupShift a b (restriction (resplit g a b (extendSubset S)) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [selectShift,centeredMap,groupShift,restriction]
  | add F G hF hG =>
    rw [map_add,map_add,hF,hG]
    simp [restriction,map_add]
  | mul_X F i hF =>
    simp only [map_mul,hF]
    congr 1
    cases i with
    | inr i => simp [selectShift,centeredMap,groupShift,restriction]
    | inl i =>
      by_cases h : g i=a∨g i=b
      · by_cases hi : (⟨i,h⟩ : UnionBlock g a b)∈S
        · have hu := (extendSubset_mem S ⟨i,h⟩).2 hi
          simp [centeredMap,selectShift,groupShift,restriction,resplit,h,hi,hu]
        · have hu : i∉extendSubset S := fun hu=>hi ((extendSubset_mem S ⟨i,h⟩).1 hu)
          simp [centeredMap,selectShift,groupShift,restriction,resplit,h,hi,hu,hne]
      · have hb : g i≠b := fun hb=>h (Or.inr hb)
        have ha : g i≠a := fun ha=>h (Or.inl ha)
        simp [centeredMap,selectShift,groupShift,restriction,resplit,h,ha,hb]

/-- Evaluation t→X_b−X_a is a left inverse on the grouped
polynomial ring. Therefore t-divisibility from the genuine
shift implies difference-divisibility of the actual grouped P. -/
noncomputable def undoGroupShift {k s : ℕ} (a b : Fin k) :
    Polynomial (RPoly k s)→+*RPoly k s :=
  Polynomial.eval₂RingHom (RingHom.id _) (MvPolynomial.X (Sum.inl b)-MvPolynomial.X (Sum.inl a))

theorem undo_groupShift {k s : ℕ} (a b : Fin k) (P : RPoly k s) :
    undoGroupShift a b (groupShift a b P)=P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [undoGroupShift,groupShift]
  | add F G hF hG => simp [map_add,hF,hG]
  | mul_X F i hF =>
    simp only [map_mul,hF]
    congr 1
    by_cases h : i=Sum.inl b
    · subst i
      simp [undoGroupShift,groupShift] <;> ring
    · simp [undoGroupShift,groupShift,h]

end FQHEResearch.JainA02GroupingShiftBridge
