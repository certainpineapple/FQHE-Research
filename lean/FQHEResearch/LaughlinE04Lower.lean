import FQHEResearch.LaughlinE04Injection
import FQHEResearch.LaughlinE04Rect
import Mathlib.LinearAlgebra.LinearIndependent.Basic

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n u d m L r : ℕ}

def elem (n j : ℕ) : P n := esymm (Fin n) ℝ j

def eRow (t : Rect n u d) : P n :=
  ∏ j : Fin n, elem n (j.val + 1) ^ columns t j

def putElem (n : ℕ) : P n →ₐ[ℝ] P n := aeval (fun i => elem n (i.val+1))

theorem putElem_injective (n : ℕ) : Function.Injective (putElem n) := by
  intro p q h
  apply esymmAlgHom_fin_injective ℝ (le_refl n)
  apply Subtype.ext
  rw [esymmAlgHom_apply, esymmAlgHom_apply]
  exact h

theorem putElem_monomial (t : Rect n u d) :
    putElem n (monomial (columns t) 1) = eRow t := by
  rw [putElem, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

lemma elem_bound (i j : Fin n) : degreeOf i (elem n (j.val+1)) ≤ 1 := by
  rw [elem, degreeOf_def, degrees_esymm _ _ (by omega) (by simp; omega)]
  simp

lemma eRow_bound (t : Rect n u d) (i : Fin n) : degreeOf i (eRow t) ≤ u := by
  unfold eRow
  refine (degreeOf_prod_le _ _ _).trans ((sum_le_sum ?_).trans (column_count t))
  intro j _
  refine (degreeOf_pow_le _ _ _).trans ?_
  simpa using Nat.mul_le_mul_left (columns t j) (elem_bound i j)

theorem eRow_independent (hm : m + 1 = 2*r) (hL : u + r*(n-1) ≤ L) :
    LinearIndependent ℝ (fun t : Rect n u d => readout n m L (eRow t)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have hb : ∀ e ∈ (∑ s, c s • eRow s).support, Fits u e := by
    intro e he i
    refine (monomial_le_degreeOf i he).trans ((degreeOf_sum_le _ _ _).trans ?_)
    refine Finset.sup_le fun s _ => ?_
    rw [smul_eq_C_mul]
    exact (degreeOf_C_mul_le _ _ _).trans (eRow_bound s i)
  have hz := readout_injective_box hm hL _ hb (by simpa only [map_sum, map_smul] using hc)
  have h0 : (∑ s, c s • (monomial (columns s) 1 : P n)) = 0 := by
    apply putElem_injective n
    simpa only [map_sum, map_smul, putElem_monomial, map_zero] using hz
  have ht := congrArg (coeff (columns t)) h0
  rw [coeff_sum, sum_eq_single t] at ht
  · simpa [coeff_smul, coeff_monomial] using ht
  · intro s _ hs
    simp [coeff_smul, coeff_monomial, columns_injective.ne hs]
  · simp

end FQHEResearch.LaughlinE04
