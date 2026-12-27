import FQHEResearch.JainA05LocalRows
import FQHEResearch.ChargedWClearedRow
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Paper I, §§9 and 11. The ordered differential sweep is multilinear
in the whole polynomial row at each particle, for arbitrary input. -/

open Polynomial
open Function
namespace FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA05LocalRows

variable {q : ℕ}

theorem localRow_apply (r : Row) (i : Fin (q+1)) (f : P q) :
    localRow r i f = chargedRowAt i r.1 r.2 f := rfl

theorem lift_smul (i : Fin (q+1)) (a : ℂ) (f : ℂ[X]) :
    chargedLiftRow i (a • f) = MvPolynomial.C a * chargedLiftRow i f := by
  rw [smul_eq_C_mul,chargedLiftRow_mul,chargedLiftRow_C]

noncomputable def rowOperator (i : Fin (q+1)) : Row →ₗ[ℂ] Op (P q) where
  toFun := fun r => localRow r i
  map_add' r s := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.add_apply,localRow_apply,chargedRowAt,Prod.fst_add,Prod.snd_add,
      chargedLiftRow_add]
    ring
  map_smul' a r := by
    apply LinearMap.ext
    intro f
    simp only [RingHom.id_apply,LinearMap.smul_apply,localRow_apply,chargedRowAt,
      Prod.smul_fst,Prod.smul_snd,lift_smul]
    rw [Algebra.smul_def]
    change _ = MvPolynomial.C a * _
    ring

theorem assign_update (r : Fin (q+1) → Row) (i : Fin (q+1)) (s : Row) :
    (fun j => localRow (update r i s j) j) =
      update (fun j => localRow (r j) j) i (rowOperator i s) := by
  funext j
  by_cases h : j = i
  · subst j; simp only [update_self]; rfl
  · simp only [update_of_ne h]

noncomputable def sweepRows (H : P q) :
    MultilinearMap ℂ (fun _ : Fin (q+1) => Row) (P q) := by
  refine MultilinearMap.mk' (fun r => sweep (fun i => localRow (r i) i)
    (List.finRange (q+1)) H) ?_ ?_
  · intro r i x y
    simp only [assign_update,map_add]
    simpa only [one_smul] using sweep_linear_at (fun j => localRow (r j) j)
      _ (List.nodup_finRange _) i (by simp) (rowOperator i x) (rowOperator i y) 1 1 H
  · intro r i a x
    simp only [assign_update,map_smul]
    simpa only [zero_smul,add_zero] using sweep_linear_at (fun j => localRow (r j) j)
      _ (List.nodup_finRange _) i (by simp) (rowOperator i x) (rowOperator i x) a 0 H

theorem sweepRows_apply (H : P q) (r : Fin (q+1) → Row) :
    sweepRows H r = sweep (fun i => localRow (r i) i) (List.finRange (q+1)) H := rfl

end FQHEResearch.JainA05RowSweep
