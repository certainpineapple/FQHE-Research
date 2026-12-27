import FQHEResearch.JainA05DetectorRows

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q p : ℕ}

noncomputable def outer (r : Fin (q+1) → Row) (H : P (q+2)) : P (q+2) :=
  sweep (fun j => localRow (prepend (0:Row) 0 r j) j)
    ((List.finRange (q+1)).map (fun j => j.succ.succ)) H

theorem sweep_prepend (u v : Row) (r : Fin (q+1) → Row) (H : P (q+2)) :
    sweepRows H (prepend u v r) = localRow u 0 (localRow v 1 (outer r H)) := by
  have he : List.finRange (q+3) = [0,1] ++ (List.finRange (q+1)).map (fun i => i.succ.succ) := by
    rw [List.finRange_succ_eq_map,List.finRange_succ_eq_map,List.map_cons,List.map_map]
    rfl
  rw [sweepRows_apply,he]
  simp only [List.cons_append,List.nil_append,sweep,prepend_zero,prepend_one,outer]
  apply congrArg (localRow u 0)
  apply congrArg (localRow v 1)
  apply sweep_congr
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  simp

theorem outer_specialize (w : ℂ) (r : Fin (q+1) → Row) (H : P (q+2)) :
    chargedPairSpecialize (q+1) w (outer r H) =
      sweepRows (chargedPairSpecialize (q+1) w H) r := by
  rw [outer,sweepRows_apply]
  induction List.finRange (q+1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,sweep,sweep,prepend_succ,localRow_apply,
      chargedPairSpecialize_row_tail,ih]
    rfl

theorem outer_mul (p : ℕ) (r : Fin (q+1) → Row) (H : P (q+2)) :
    outer r ((chargedDifference 0 1)^p * H) =
      (chargedDifference 0 1)^p * outer r H := by
  unfold outer
  induction List.finRange (q+1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,sweep,sweep,ih]
    apply chargedRowAt_mul_independent
    have h : (1 : Fin (q+3)) ≠ i.succ.succ :=
      fun h => (Fin.succ_ne_zero _) (Fin.succ_inj.mp h.symm)
    simp [chargedB01Partial_pow,chargedDifference,FQHEResearch.chargedPartial_sub,
      chargedPartial_X,h,Ne.symm (Fin.succ_ne_zero i.succ)]

theorem read_sweep (hp : 1 ≤ p) (τ : Perm (Fin 3)) (w : ℂ)
    (z : Fin (q+1) → ℂ) (d : Exp q) (r : Polynomial ℂ)
    (t : Fin (q+1) → Row) (H : P (q+2)) :
    let R := dedicated p w r
    let F := (chargedDifference (0 : Fin (q+3)) 1)^p * H
    atPair (leftOrder p τ) (rightOrder p τ) w z d
      (sweepRows F (prepend (E R) (prime p R) t) -
       sweepRows F (prepend (prime p R) (E R) t)) =
      (edge p τ * 2 * (r.eval w)^2) *
        coeff d (shift z (sweepRows (chargedPairSpecialize (q+1) w H) t)) := by
  dsimp only
  rw [sweep_prepend,sweep_prepend,outer_mul,dedicated_read hp,outer_specialize]

end FQHEResearch.JainA05Detector
