import FQHEResearch.JainA05PairJet

/-! Paper I, §9. Moving the pair readout through the remaining
rows retains every derivative of a cross factor. -/

open MvPolynomial
namespace FQHEResearch.JainA05PairSweep
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA05PairJet

variable {q p : ℕ}

noncomputable def assigned (r : Fin (q+1) → Row) : P q →ₗ[ℂ] P q where
  toFun H := sweepRows H r
  map_add' f g := by
    simp only [sweepRows_apply]
    induction List.finRange (q+1) with
    | nil => rfl
    | cons i l ih => simp only [sweep,ih,map_add]
  map_smul' a f := sweep_smul _ _ _ _

def tail (r : Fin (q+3) → Row) (i : Fin (q+1)) : Row := r i.succ.succ

theorem reduce_sweep (p : ℕ) (w : ℂ) (r : Fin (q+3) → Row) (H : P (q+2)) :
    chargedPowerPairReduction p (q+1) w (sweepRows H r) =
    assigned (tail r) (chargedPowerPairReduction p (q+1) w
      (localRow (r 0) 0 (localRow (r 1) 1 H))) := by
  have he : List.finRange (q+3) = [0,1] ++ (List.finRange (q+1)).map (fun i => i.succ.succ) := by
    rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  have hperm : (List.finRange (q+3)).Perm
      ((List.finRange (q+1)).map (fun i => i.succ.succ) ++ [0,1]) := by
    rw [he]
    apply List.perm_append_comm
  change _ = sweepRows _ _
  rw [sweepRows_apply,sweep_perm r hperm,sweepRows_apply]
  clear he hperm
  induction List.finRange (q+1) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.cons_append,sweep,localRow_apply,chargedPowerPairReduction_row_tail]
    rw [ih]
    rfl

theorem swap_tail (r : Fin (q+3) → Row) :
    tail (r ∘ Equiv.swap 0 1) = tail r := by
  funext i
  have hne : i.succ.succ ≠ (1 : Fin (q+3)) := by
    intro h
    exact Fin.succ_ne_zero i (Fin.succ_inj.mp h)
  simp only [tail,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]

theorem reduce_swap (hp : 1 ≤ p) (w : ℂ) (r : Fin (q+3) → Row) (H : P (q+2)) :
    chargedPowerPairReduction p (q+1) w (sweepRows ((chargedDifference 0 1)^p*H) r) -
    chargedPowerPairReduction p (q+1) w
      (sweepRows ((chargedDifference 0 1)^p*H) (r ∘ Equiv.swap 0 1)) =
    (chargedPowerPairScalar p 1 * (left p w (r 0)*right w (r 1) -
      left p w (r 1)*right w (r 0))) •
        sweepRows (chargedPairSpecialize (q+1) w H) (tail r) := by
  rw [reduce_sweep,reduce_sweep,swap_tail,← map_sub,← map_sub]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [jet hp,map_smul]
  rfl

end FQHEResearch.JainA05PairSweep
