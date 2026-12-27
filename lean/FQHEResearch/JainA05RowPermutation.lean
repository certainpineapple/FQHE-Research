import FQHEResearch.JainA05RowSweep
import FQHEResearch.JainA01LocalStatistics
import FQHEResearch.JainA02PhysicalDelta

/-! Paper I, §9. Disjoint first-order rows commute. A permutation
of particle labels therefore reindexes the full sweep exactly. -/

open scoped BigOperators
namespace FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA01LocalStatistics

variable {q : ℕ}

theorem charged_eq_Delta (q : ℕ) : chargedVandermonde (q:=q+1) = Delta q := by
  unfold chargedVandermonde Delta
  exact Finset.prod_subtype (p := fun e : Fin (q+1) × Fin (q+1) => e.1.val < e.2.val)
    _ (by intro e; simp) (fun e => chargedDifference e.1 e.2)

theorem sweep_perm (r : Fin (q+1) → Row) {l m : List (Fin (q+1))}
    (h : l.Perm m) (f : P q) :
    sweep (fun i => localRow (r i) i) l f = sweep (fun i => localRow (r i) i) m f := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [sweep,sweep,ih]
  | swap i j l =>
    by_cases he : i = j
    · subst j; rfl
    · exact chargedRowAt_commute j i (Ne.symm he) _ _ _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sweep_smul (F : Fin (q+1) → Op (P q)) (l : List (Fin (q+1))) (a : ℂ) (f : P q) :
    sweep F l (a • f) = a • sweep F l f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [sweep,sweep,ih,map_smul]

theorem lift_perm (σ : Equiv.Perm (Fin (q+1))) (i : Fin (q+1)) (f : Polynomial ℂ) :
    MvPolynomial.rename σ (chargedLiftRow i f) = chargedLiftRow (σ i) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [chargedLiftRow_add,map_add,hf,hg,chargedLiftRow_add]
  | monomial n c => simp [chargedLiftRow,Polynomial.eval₂_monomial]

theorem localRow_perm (σ : Equiv.Perm (Fin (q+1))) (i : Fin (q+1)) (r : Row) (f : P q) :
    MvPolynomial.rename σ (localRow r i f) =
      localRow r (σ i) (MvPolynomial.rename σ f) := by
  simp only [localRow_apply,chargedRowAt,map_add,map_mul,lift_perm,partial_perm_covariant]

theorem sweep_rename (σ : Equiv.Perm (Fin (q+1))) (r : Fin (q+1) → Row)
    (l : List (Fin (q+1))) (f : P q) :
    MvPolynomial.rename σ (sweep (fun i => localRow (r i) i) l f) =
      sweep (fun i => localRow (r (σ.symm i)) i) (l.map σ) (MvPolynomial.rename σ f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,sweep,sweep,localRow_perm,ih,σ.symm_apply_apply]

theorem sweepRows_perm (σ : Equiv.Perm (Fin (q+1))) (r : Fin (q+1) → Row) (f : P q) :
    MvPolynomial.rename σ (sweepRows f r) = sweepRows (MvPolynomial.rename σ f) (r ∘ σ.symm) := by
  rw [sweepRows_apply,sweepRows_apply,sweep_rename]
  exact sweep_perm (r ∘ σ.symm) σ.map_finRange_perm _

end FQHEResearch.JainA05RowPermutation
