import FQHEResearch.ChargedB03Orbitals

/-! Enumerate the occupied orbitals by arbitrary bijections.
The matrix of their two kinds of dual coordinates is the identity. -/

namespace FQHEResearch.SingleHole
open Exciton JainA05LocalRows JainA05LocalOrders JainA05RankStability.Exterior

variable {k l u : ℕ} (d : Fin k ≃ Fin l ⊕ Fin u) (s : ℂ)

noncomputable def block (i : Fin k) : Row :=
  Sum.elim (fun j => e j.val) (fun j => upper s j.val) (d i)

def grade (i : Fin k) : ℕ :=
  Sum.elim (fun j => j.val+1) (fun j => j.val) (d i)

noncomputable def coordinate (i : Fin k) : Row →ₗ[ℂ] ℂ :=
  Sum.elim (fun j => lowerCoord s j.val) (fun j => upperCoord j.val) (d i)

theorem block_grade (i : Fin k) : RowGrade (block d s i) (grade d i) := by
  unfold block grade
  cases d i with
  | inl j => simp [RowGrade,e,Polynomial.coeff_X_pow]
  | inr j => exact upper_grade s j.val

theorem block_minor :
    Matrix.of (fun i j => coordinate d s j (block d s i)) = 1 := by
  ext i j
  have he : (if i = j then (1:ℂ) else 0) = if d i = d j then 1 else 0 := by
    simp only [d.injective.eq_iff]
  rw [Matrix.of_apply,Matrix.one_apply,he]
  unfold coordinate block
  cases d i <;> cases d j <;> simp [Fin.ext_iff,eq_comm]

theorem grade_sum :
    (∑ i, grade d i) = l.choose 2 + l + u.choose 2 := by
  have he (n : ℕ) : ∑ i : Fin n, i.val = n.choose 2 := by
    simpa only [Finset.sum_range_id,Nat.choose_two_right,id] using
      Fin.sum_univ_eq_sum_range (fun j => j) n
  rw [← d.symm.sum_comp,Fintype.sum_sum_type]
  simp [grade,Finset.sum_add_distrib,he]

def Closed (R : Fin k → Row) : Prop :=
  ∀ i, rowDeriv (R i) = 0 ∨ ∃ j, i ≠ j ∧ ∃ c : ℂ, rowDeriv (R i) = c • R j

theorem block_closed : Closed (block d s) := by
  intro i
  cases hi : d i with
  | inl j =>
    have he : block d s i = e j.val := by simp [block,hi]
    rw [he,derive_e]
    by_cases h : j.val = 0
    · left; simp [h]
    let t : Fin l := ⟨j.val-1,by omega⟩
    refine Or.inr ⟨d.symm (.inl t),?_,j.val,?_⟩
    · rw [ne_eq,← d.injective.eq_iff,hi,d.apply_symm_apply]
      exact fun hh => (show j.val ≠ t.val by unfold t; simp; omega)
        (congrArg Fin.val (Sum.inl.inj hh))
    · simp [block,t]
  | inr j =>
    have he : block d s i = upper s j.val := by simp [block,hi]
    rw [he,derive_upper]
    by_cases h : j.val = 0
    · left; simp [h]
    let t : Fin u := ⟨j.val-1,by omega⟩
    refine Or.inr ⟨d.symm (.inr t),?_,j.val,?_⟩
    · rw [ne_eq,← d.injective.eq_iff,hi,d.apply_symm_apply]
      exact fun hh => (show j.val ≠ t.val by unfold t; simp; omega)
        (congrArg Fin.val (Sum.inr.inj hh))
    · simp [block,t]

end FQHEResearch.SingleHole
