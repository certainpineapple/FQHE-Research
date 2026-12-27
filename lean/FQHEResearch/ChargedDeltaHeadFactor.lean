import FQHEResearch.ChargedDeltaFactor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

theorem chargedVandermonde_nested (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ) =
      ∏ i : Fin q, ∏ j : Fin q, (if i<j then chargedDifference i j else 1) := by
  classical
  simp only [chargedVandermonde,Finset.prod_filter,Fintype.prod_prod_type]

theorem chargedVandermonde_head (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ) =
      (∏ j : Fin q,chargedDifference (0 : Fin (q+1)) j.succ) *
      rename Fin.succ (chargedVandermonde : MvPolynomial (Fin q) ℂ) := by
  classical
  rw [chargedVandermonde_nested,chargedVandermonde_nested,Fin.prod_univ_succ,map_prod]
  simp only [Fin.prod_univ_succ,lt_irrefl,if_false,one_mul,Fin.succ_pos,if_true,
    Fin.not_lt_zero,Fin.succ_lt_succ_iff,map_prod,apply_ite,map_one,chargedDifference,
    map_sub,rename_X]

noncomputable def chargedPairCross (q : ℕ) : MvPolynomial (Fin (q+2)) ℂ :=
  ∏ j : Fin q,
    (chargedDifference (0 : Fin (q+2)) j.succ.succ *
      chargedDifference (1 : Fin (q+2)) j.succ.succ)

noncomputable def chargedPairSpectatorFactor (q : ℕ) : MvPolynomial (Fin (q+2)) ℂ :=
  (chargedPairCross q)^2 *
    (rename (fun j : Fin q=>j.succ.succ) (chargedVandermonde : MvPolynomial (Fin q) ℂ))^2

theorem chargedVandermonde_two_heads (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ) =
      chargedDifference (0 : Fin (q+2)) 1 * chargedPairCross q *
      rename (fun j : Fin q=>j.succ.succ) (chargedVandermonde : MvPolynomial (Fin q) ℂ) := by
  classical
  rw [chargedVandermonde_head (q+1),chargedVandermonde_head q,Fin.prod_univ_succ,
    map_mul,map_prod,rename_rename]
  simp only [chargedDifference,map_sub,rename_X,Fin.succ_zero_eq_one,Function.comp_def,
    chargedPairCross,Finset.prod_mul_distrib]
  ring

theorem chargedVandermonde_sq_two_heads (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^2 =
      (chargedDifference (0 : Fin (q+2)) 1)^2 * chargedPairSpectatorFactor q := by
  rw [chargedVandermonde_two_heads]
  unfold chargedPairSpectatorFactor
  ring

end FQHEResearch
