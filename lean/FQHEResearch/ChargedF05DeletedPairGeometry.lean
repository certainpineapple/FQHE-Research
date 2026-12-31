import FQHEResearch.ChargedF06CandidateEval
import Mathlib.Data.Fintype.EquivFin

/-! Exact finite slot geometry for a deleted particle and two
remaining coincident pairs. No numerical assumptions on positions. -/
namespace FQHEResearch.OrbitalWindow.Mark
open Finset Equiv

/-- Source slots: deleted x, u,u,v,v, then n+1 free coordinates.
Target slots: x,u,v, then those same free coordinates. -/
def deletedPairCollapse (n : ℕ) (i : Fin (n+6)) : Fin (n+4) :=
  ⟨if i.val=0 then 0 else if i.val≤2 then 1 else if i.val≤4 then 2 else i.val-2,
    by split_ifs <;> omega⟩

def survivingLarge (n : ℕ) (σ : Perm (Fin (n+6))) : Fin (n+4) → Fin (n+4) :=
  deletedPairCollapse n ∘ σ ∘ Fin.castAdd 2

def survivingSmall (n : ℕ) (σ : Perm (Fin (n+6))) : Fin 2 → Fin (n+4) :=
  deletedPairCollapse n ∘ σ ∘ Fin.natAdd (n+4)

/-- Every full label is in exactly one original block. If the large
block survives a merger, one of the two repeated labels must belong
to the size-two block. -/
theorem small_hits (n : ℕ) (σ : Perm (Fin (n+6)))
    (h : Function.Injective (survivingLarge n σ))
    (a b : Fin (n+6)) (hab : a ≠ b)
    (he : deletedPairCollapse n a = deletedPairCollapse n b) :
    ∃ j : Fin 2, survivingSmall n σ j = deletedPairCollapse n a := by
  classical
  by_contra! hn
  let A := σ.symm a
  let B := σ.symm b
  have hA : A.val < n+4 := by
    by_contra! hA
    let j : Fin 2 := ⟨A.val-(n+4),by have := A.isLt; omega⟩
    have hj : Fin.natAdd (n+4) j = A := by
      apply Fin.ext
      change n+4+(A.val-(n+4))=A.val
      omega
    apply hn j
    unfold survivingSmall
    rw [Function.comp_apply,Function.comp_apply,hj]
    exact congrArg (deletedPairCollapse n) (σ.apply_symm_apply a)
  have hB : B.val < n+4 := by
    by_contra! hB
    let j : Fin 2 := ⟨B.val-(n+4),by have := B.isLt; omega⟩
    have hj : Fin.natAdd (n+4) j = B := by
      apply Fin.ext
      change n+4+(B.val-(n+4))=B.val
      omega
    apply hn j
    unfold survivingSmall
    rw [Function.comp_apply,Function.comp_apply,hj]
    exact (congrArg (deletedPairCollapse n) (σ.apply_symm_apply b)).trans he.symm
  let i : Fin (n+4) := ⟨A.val,hA⟩
  let j : Fin (n+4) := ⟨B.val,hB⟩
  have hi : Fin.castAdd 2 i = A := Fin.ext rfl
  have hj : Fin.castAdd 2 j = B := Fin.ext rfl
  have he' : survivingLarge n σ i = survivingLarge n σ j := by
    unfold survivingLarge
    simp only [Function.comp_apply,hi,hj,A,B,σ.apply_symm_apply,he]
  have hij := h he'
  apply hab
  apply σ.symm.injective
  exact hi.symm.trans ((congrArg (Fin.castAdd 2) hij).trans hj)

/-- Both distinct centers must occur exactly once in the two-label
block of a surviving term. -/
theorem survivingSmall_centers (n : ℕ) (σ : Perm (Fin (n+6)))
    (h : Function.Injective (survivingLarge n σ)) :
    (survivingSmall n σ 0 = 1 ∧ survivingSmall n σ 1 = 2) ∨
      (survivingSmall n σ 0 = 2 ∧ survivingSmall n σ 1 = 1) := by
  have h1 : (1 : Fin (n+6)).val = 1 := by
    change 1 % (n+6) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Fin (n+6)).val = 2 := by
    change 2 % (n+6) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (3 : Fin (n+6)).val = 3 := by
    change 3 % (n+6) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have h4 : (4 : Fin (n+6)).val = 4 := by
    change 4 % (n+6) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have v1 : (1 : Fin (n+4)).val = 1 := by
    change 1 % (n+4) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have v2 : (2 : Fin (n+4)).val = 2 := by
    change 2 % (n+4) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have he₁ : deletedPairCollapse n 1 = (1 : Fin (n+4)) := by
    apply Fin.ext
    change (if (1 : Fin (n+6)).val=0 then 0 else if (1 : Fin (n+6)).val≤2 then 1 else if (1 : Fin (n+6)).val≤4 then 2 else (1 : Fin (n+6)).val-2) = (1 : Fin (n+4)).val
    rw [h1,v1] <;> decide
  have he₂ : deletedPairCollapse n 2 = (1 : Fin (n+4)) := by
    apply Fin.ext
    change (if (2 : Fin (n+6)).val=0 then 0 else if (2 : Fin (n+6)).val≤2 then 1 else if (2 : Fin (n+6)).val≤4 then 2 else (2 : Fin (n+6)).val-2) = (1 : Fin (n+4)).val
    rw [h2,v1] <;> decide
  have he₃ : deletedPairCollapse n 3 = (2 : Fin (n+4)) := by
    apply Fin.ext
    change (if (3 : Fin (n+6)).val=0 then 0 else if (3 : Fin (n+6)).val≤2 then 1 else if (3 : Fin (n+6)).val≤4 then 2 else (3 : Fin (n+6)).val-2) = (2 : Fin (n+4)).val
    rw [h3,v2] <;> decide
  have he₄ : deletedPairCollapse n 4 = (2 : Fin (n+4)) := by
    apply Fin.ext
    change (if (4 : Fin (n+6)).val=0 then 0 else if (4 : Fin (n+6)).val≤2 then 1 else if (4 : Fin (n+6)).val≤4 then 2 else (4 : Fin (n+6)).val-2) = (2 : Fin (n+4)).val
    rw [h4,v2] <;> decide
  have hn12 : (1 : Fin (n+6)) ≠ 2 := by
    intro e
    have hh := congrArg Fin.val e
    rw [h1,h2] at hh
    omega
  have hn34 : (3 : Fin (n+6)) ≠ 4 := by
    intro e
    have hh := congrArg Fin.val e
    rw [h3,h4] at hh
    omega
  obtain ⟨i,hi⟩ := small_hits n σ h 1 2 hn12 (he₁.trans he₂.symm)
  obtain ⟨j,hj⟩ := small_hits n σ h 3 4 hn34 (he₃.trans he₄.symm)
  rw [he₁] at hi
  rw [he₃] at hj
  have hn : i ≠ j := by
    intro e
    subst j
    have hh := hi.symm.trans hj
    have hv := congrArg Fin.val hh
    rw [v1,v2] at hv
    omega
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact Or.inl ⟨hi,hj⟩
  · exact Or.inr ⟨hj,hi⟩
  · exact (hn rfl).elim

end FQHEResearch.OrbitalWindow.Mark
