import FQHEResearch.JainA05RowProducts

/-! Paper I, §9. Before imposing exchange statistics the row span is
an ideal, and multiplying the input can only decrease this span. -/

open MvPolynomial
namespace FQHEResearch.JainA05RowSpan
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA05RowProducts

variable {q : ℕ} {H f : P q}

noncomputable def rowSpan (H : P q) : Submodule ℂ (P q) :=
  Submodule.span ℂ (Set.range (sweepRows H))

theorem sweep_mem (H : P q) (r : Fin (q+1) → Row) : sweepRows H r ∈ rowSpan H :=
  Submodule.subset_span (Set.mem_range_self r)

theorem sweep_add (r : Fin (q+1) → Row) (l : List (Fin (q+1))) (f g : P q) :
    sweep (fun i => localRow (r i) i) l (f+g) =
      sweep (fun i => localRow (r i) i) l f + sweep (fun i => localRow (r i) i) l g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [sweep,sweep,sweep,ih,map_add]

theorem sweep_const (r : Fin (q+1) → Row) (a : ℂ) (H : P q) :
    sweepRows (C a * H) r = a • sweepRows H r := by
  have he : C a * H = a • H := (Algebra.smul_def a H).symm
  rw [he,sweepRows_apply,sweepRows_apply,sweep_smul]

theorem X_mul_mem (i : Fin (q+1)) (hf : f ∈ rowSpan H) : X i * f ∈ rowSpan H := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    have h := sweep_left i Polynomial.X r H
    rw [show chargedLiftRow i Polynomial.X = X i by simp [chargedLiftRow]] at h
    rw [← h]
    exact sweep_mem _ _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ ih ik => rw [mul_add]; exact Submodule.add_mem _ ih ik
  | smul c f _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih

theorem mul_mem (g : P q) (hf : f ∈ rowSpan H) : g*f ∈ rowSpan H := by
  induction g using MvPolynomial.induction_on with
  | C c => have h := (rowSpan H).smul_mem c hf; rw [Algebra.smul_def] at h; exact h
  | add g h ih ik => rw [add_mul]; exact Submodule.add_mem _ ih ik
  | mul_X g i ih => rw [mul_comm g,mul_assoc]; exact X_mul_mem i ih

theorem input_mul_mem (g : P q) (r : Fin (q+1) → Row) (H : P q) :
    sweepRows (g*H) r ∈ rowSpan H := by
  induction g using MvPolynomial.induction_on generalizing r with
  | C c => rw [sweep_const]; exact Submodule.smul_mem _ _ (sweep_mem _ _)
  | add g h ih ik =>
    rw [add_mul,sweepRows_apply,sweep_add]
    exact Submodule.add_mem _ (ih r) (ik r)
  | mul_X g i ih =>
    have he := sweep_right i Polynomial.X r (g*H)
    rw [show chargedLiftRow i Polynomial.X = X i by simp [chargedLiftRow]] at he
    rw [mul_comm g,mul_assoc,← he]
    exact ih _

theorem input_mul_le (g H : P q) : rowSpan (g*H) ≤ rowSpan H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact input_mul_mem g r H

end FQHEResearch.JainA05RowSpan
