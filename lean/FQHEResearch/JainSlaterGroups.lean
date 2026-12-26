import FQHEResearch.JainPairPrefix
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix Equiv Equiv.Perm
open scoped BigOperators

namespace FQHEResearch.JainSlaterGroups

variable {ι V R : Type*} [Fintype ι] [DecidableEq ι]
  [DecidableEq V] [CommRing R]

/-- The actual matrix of allowed Slater row assignments for a fixed
column displacement choice: disallowed entries are exactly zero. -/
def restrictedSlater (A : Matrix ι ι R) (row col : ι → V) :
    Matrix ι ι R := fun i j => if row i=col j then A i j else 0

/-- Leibniz expansion: exactly the label-preserving determinant terms
survive, retaining their actual signs. This is a sum over actual
permutations, not an assumed product of local determinants. -/
theorem restrictedSlater_det_sum (A : Matrix ι ι R) (row col : ι → V) :
    (restrictedSlater A row col).det =
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm ι)).filter
          (fun π => ∀ j, row (π j)=col j),
        Equiv.Perm.sign π • ∏ j, A (π j) j := by
  classical
  rw [Matrix.det_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : ∀ j, row (π j)=col j
  · simp only [if_pos h]
    congr 1
    exact Finset.prod_congr rfl (fun j _ => by simp [restrictedSlater,h j])
  · obtain ⟨j,hj⟩ := not_forall.mp h
    have hz : (∏ i : ι, restrictedSlater A row col (π i) i)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [restrictedSlater,hj])
    simp [h,hz]

/-- The principal matrix of one displacement fiber. -/
def displacementFiber (A : Matrix ι ι R) (c : ι → V) (v : V) :
    Matrix {i // c i=v} {i // c i=v} R :=
  A.submatrix Subtype.val Subtype.val

private def restrictLabels (A : Matrix ι ι R) (c : ι → V) (s : Finset V) :
    Matrix {i // c i∈s} {i // c i∈s} R :=
  A.submatrix Subtype.val Subtype.val

private def insertLabelsEquiv (c : ι → V) (s : Finset V) (v : V) (hv : v∉s) :
    {i // c i=v} ⊕ {i // c i∈s} ≃ {i // c i∈insert v s} := by
  refine ⟨fun z => match z with
    | .inl i => ⟨i.1,Finset.mem_insert.mpr (Or.inl i.2)⟩
    | .inr i => ⟨i.1,Finset.mem_insert.mpr (Or.inr i.2)⟩,
    fun i => if h : c i.1=v then .inl ⟨i.1,h⟩ else
      .inr ⟨i.1,(Finset.mem_insert.mp i.2).resolve_left h⟩,?_,?_⟩
  · rintro (i|i)
    · simp [i.2]
    · have hi : c i.1≠v := fun h => hv (h ▸ i.2)
      simp [hi]
  · intro i
    by_cases h : c i.1=v <;> simp [h]

private theorem restrictLabels_det (A : Matrix ι ι R) (c : ι → V)
    (hzero : ∀ i j, c i≠c j → A i j=0) (s : Finset V) :
    (restrictLabels A c s).det = ∏ v ∈ s,(displacementFiber A c v).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    letI : IsEmpty {i // c i∈(∅ : Finset V)} := ⟨fun i => Finset.not_mem_empty _ i.2⟩
    rw [Matrix.det_isEmpty,Finset.prod_empty]
  | @insert v s hv ih =>
    let e := insertLabelsEquiv c s v hv
    have he : (restrictLabels A c (insert v s)).submatrix e e =
        fromBlocks (displacementFiber A c v) 0 0 (restrictLabels A c s) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · rfl
      · change A i.1 j.1=0
        apply hzero
        intro h
        apply hv
        rw [← i.2,h]
        exact j.2
      · change A i.1 j.1=0
        apply hzero
        intro h
        apply hv
        rw [← j.2,← h]
        exact i.2
      · rfl
    calc
      _ = ((restrictLabels A c (insert v s)).submatrix e e).det :=
        (Matrix.det_submatrix_equiv_self e _).symm
      _ = (displacementFiber A c v).det*(restrictLabels A c s).det := by
        rw [he,Matrix.det_fromBlocks_zero₂₁]
      _ = _ := by rw [ih,Finset.prod_insert hv]

/-- Actual block determinant factorization with arbitrary fiber sizes:
the single endpoint rows need not be artificially doubled. -/
theorem det_displacement_fibers [Fintype V] (A : Matrix ι ι R) (c : ι → V)
    (hzero : ∀ i j, c i≠c j→A i j=0) :
    A.det=∏ v,(displacementFiber A c v).det := by
  let e : {i // c i∈(Finset.univ : Finset V)} ≃ ι :=
    ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Matrix.det_submatrix_equiv_self e A).symm.trans
    (restrictLabels_det A c hzero Finset.univ)

/-- Aligning one fixed allowed column assignment to the row labels
produces the product of fibers, retaining the original permutation
sign. The aligning permutation is a supplied witness, whose physical
construction is separate. -/
theorem alignedSlater_product [Fintype V] (A : Matrix ι ι R) (row col : ι → V)
    (base : Equiv.Perm ι) (halign : ∀ i,col (base i)=row i) :
    ((Equiv.Perm.sign base : ℤ) : R)*(restrictedSlater A row col).det =
      ∏ v,(displacementFiber ((restrictedSlater A row col).submatrix id base) row v).det := by
  have h := det_displacement_fibers ((restrictedSlater A row col).submatrix id base) row
    (by
      intro i j hij
      simp [restrictedSlater,halign j,hij])
  rw [Matrix.det_permute'] at h
  exact h

/-- Actual signs for independent pair reversals relative to any
fixed frame. This is what allows the local exchange sign to be
included before summation. -/
theorem orientation_sign {κ : Type*} [Fintype κ] [DecidableEq κ]
    (base e : κ × Bool ≃ ι) (u : κ → Equiv.Perm Bool) :
    sign (base.symm.trans ((prodCongrRight u).trans e)) =
      sign (base.symm.trans e)*∏ k,sign (u k) := by
  let v := prodCongrRight u
  let c := (base.symm.trans v).trans base
  have he : base.symm.trans (v.trans e)=base.symm.trans e*c := by
    ext i
    simp [c]
  change sign (base.symm.trans (v.trans e))=_
  rw [he,map_mul,sign_symm_trans_trans]
  simpa only [v,sign_prodCongrRight]

/-- A permutation preserving each pair is precisely independent
within-pair permutations; the sign is their product. -/
theorem pairPreserving_decomposition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : Equiv.Perm (κ × Bool)) (h : ∀ k b,(π (k,b)).1=k) :
    ∃ u : κ → Equiv.Perm Bool, π=prodCongrRight u ∧
      sign π=∏ k,sign (u k) := by
  classical
  have hbit (k : κ) : Function.Bijective (fun b : Bool => (π (k,b)).2) := by
    constructor
    · intro b c he
      exact congrArg Prod.snd (π.injective (Prod.ext ((h k b).trans (h k c).symm) he))
    · intro b
      obtain ⟨⟨l,c⟩,hc⟩ := π.surjective (k,b)
      have hl : l=k := (h l c).symm.trans (congrArg Prod.fst hc)
      subst l
      exact ⟨c,congrArg Prod.snd hc⟩
  let u (k : κ) := Equiv.ofBijective (fun b : Bool => (π (k,b)).2) (hbit k)
  have he : π=prodCongrRight u := by
    ext ⟨k,b⟩
    · exact h k b
    · rfl
  exact ⟨u,he,by rw [he,sign_prodCongrRight]⟩

end FQHEResearch.JainSlaterGroups
