import FQHEResearch.JainA05RowPermutation

/-! Paper I, §9. Multiplication in one slot can be absorbed on
either side of a row. The right action includes the derivative of the
inserted polynomial. -/

open Function Polynomial
namespace FQHEResearch.JainA05RowProducts
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05RowPermutation

variable {q : ℕ}

noncomputable def leftMul (g : ℂ[X]) (r : Row) : Row :=
  (g*r.1,g*r.2)

noncomputable def rightMul (g : ℂ[X]) (r : Row) : Row :=
  (r.1*g + r.2*g.derivative,r.2*g)

theorem localRow_left (i : Fin (q+1)) (g : ℂ[X]) (r : Row) (f : P q) :
    localRow (leftMul g r) i f = chargedLiftRow i g * localRow r i f := by
  simp only [localRow_apply,chargedRowAt,leftMul,chargedLiftRow_mul]
  ring

theorem localRow_right (i : Fin (q+1)) (g : ℂ[X]) (r : Row) (f : P q) :
    localRow (rightMul g r) i f = localRow r i (chargedLiftRow i g * f) := by
  simp only [localRow_apply,chargedRowAt,rightMul,chargedLiftRow_mul,chargedLiftRow_add,
    chargedPartial_mul,chargedPartial_lift_same]
  ring

theorem sweep_mul_other (i : Fin (q+1)) (g : ℂ[X]) (r : Fin (q+1) → Row)
    (l : List (Fin (q+1))) (hi : i ∉ l) (f : P q) :
    sweep (fun j => localRow (r j) j) l (chargedLiftRow i g * f) =
      chargedLiftRow i g * sweep (fun j => localRow (r j) j) l f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [sweep,sweep,ih hi.2]
    exact chargedRowAt_mul_independent _ _ _ _ _ (chargedPartial_lift_other j i hi.1 g)

theorem sweep_head (i : Fin (q+1)) (r : Fin (q+1) → Row) (f : P q) :
    sweepRows f r = localRow (r i) i (sweep (fun j => localRow (r j) j)
      ((List.finRange (q+1)).erase i) f) :=
  sweep_perm r (List.perm_cons_erase (by simp : i ∈ List.finRange (q+1))) f

theorem sweep_updated (i : Fin (q+1)) (r : Fin (q+1) → Row) (s : Row) (f : P q) :
    sweepRows f (update r i s) = localRow s i (sweep (fun j => localRow (r j) j)
      ((List.finRange (q+1)).erase i) f) := by
  rw [sweep_head i,update_self,assign_update,sweep_update_outside _ _ _ _
    (List.nodup_finRange _).not_mem_erase]

theorem sweep_left (i : Fin (q+1)) (g : ℂ[X]) (r : Fin (q+1) → Row) (f : P q) :
    sweepRows f (update r i (leftMul g (r i))) = chargedLiftRow i g * sweepRows f r := by
  rw [sweep_updated,sweep_head i,localRow_left]

theorem sweep_right (i : Fin (q+1)) (g : ℂ[X]) (r : Fin (q+1) → Row) (f : P q) :
    sweepRows f (update r i (rightMul g (r i))) = sweepRows (chargedLiftRow i g * f) r := by
  rw [sweep_updated,sweep_head i,localRow_right,
    sweep_mul_other _ _ _ _ (List.nodup_finRange _).not_mem_erase]

end FQHEResearch.JainA05RowProducts
