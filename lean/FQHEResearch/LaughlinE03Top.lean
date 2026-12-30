import FQHEResearch.LaughlinE01Basic
import FQHEResearch.ChargedDeltaHeadFactor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators

/-! Extract the maximal orbital of one labelled particle before the cut. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin MvPolynomial

variable {n : ℕ}

def linearFactors (n : ℕ) : Polynomial (Laughlin.P n) :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (X j))

theorem linearFactors_top (n m : ℕ) :
    ((linearFactors n)^m).coeff (m*n) = 1 := by
  have hp : (linearFactors n).Monic := Polynomial.monic_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_sub_C _)
  have hd : (linearFactors n).natDegree = n := by
    rw [linearFactors, Polynomial.natDegree_prod_of_monic _ _
      (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have ht := (hp.pow m).coeff_natDegree
  rw [hp.natDegree_pow, hd] at ht
  exact ht

theorem head_factor (n : ℕ) :
    finSuccEquiv ℂ n (Δ (n+1)) = Polynomial.C (C ((-1 : ℂ)^n) * Δ n) *
      linearFactors n := by
  have he : finSuccEquiv ℂ n (rename Fin.succ (Δ n)) = Polynomial.C (Δ n) := by
    simp only [Δ, chargedVandermonde, map_prod, chargedDifference, map_sub, rename_X,
      finSuccEquiv_X_succ]
  rw [Δ, chargedVandermonde_head, map_mul, he, map_prod]
  have h (j : Fin n) :
      finSuccEquiv ℂ n (chargedDifference (0 : Fin (n+1)) j.succ) =
        -1 * (Polynomial.X - Polynomial.C (X j)) := by
    rw [chargedDifference, map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_mul, map_pow, map_pow, map_neg, map_one, map_neg, map_one, linearFactors]
  ring

theorem freeze_top (m : ℕ) (q : Exp n) :
    coeff (idx (Fin.cons (m*n) q : Exp (n+1))) (Δ (n+1) ^ m) =
      ((-1 : ℂ)^n)^m * coeff (idx q) (Δ n ^ m) := by
  have he : idx (Fin.cons (m*n) q : Exp (n+1)) = (idx q).cons (m*n) := by
    ext i
    cases i using Fin.cases <;> simp [idx]
  rw [he, ← finSuccEquiv_coeff_coeff, map_pow, head_factor, mul_pow, ← map_pow,
    Polynomial.coeff_C_mul, linearFactors_top, mul_one, mul_pow, ← map_pow, coeff_C_mul]

end FQHEResearch.LaughlinE03