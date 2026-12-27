import FQHEResearch.JainCuspNormal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! Paper I, §24. Sampling a cuspidal section at d distinct points.
We normalize the product to have value one at the origin, so that its
derivative there is a sum of reciprocals, with no logarithms. -/

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Interpolation
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspNormal

variable {d n : ℕ}

noncomputable def factor (x : ℂ) : ℂ[X] := 1 - C x⁻¹ * X

theorem product_data (x : Fin d → ℂ) (s : Finset (Fin d)) :
    let P := ∏ i ∈ s, factor (x i)
    P.natDegree ≤ s.card ∧ P.eval 0 = 1 ∧
      P.derivative.eval 0 = -∑ i ∈ s, (x i)⁻¹ := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
    obtain ⟨hdeg,h0,h1⟩ := ih
    have hf : (factor (x i)).natDegree ≤ 1 := by
      apply le_trans (natDegree_sub_le _ _)
      exact max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp))
    refine ⟨le_trans (natDegree_mul_le ..) (by omega),?_,?_⟩
    · rw [eval_mul,h0]
      simp [factor]
    · rw [derivative_mul,eval_add,eval_mul,eval_mul,h0,h1]
      simp [factor]
      ring

theorem sampled_factorization (x : Fin d → ℂ) (hx : Function.Injective x)
    (hne : ∀ i, x i ≠ 0) (f : ℂ[X]) (hd : f.natDegree ≤ d) (he : ∀ i, f.eval (x i) = 0) :
    f = C (f.eval 0) * ∏ i, factor (x i) := by
  let P := ∏ i, factor (x i)
  have hP := product_data x Finset.univ
  have hdeg : P.natDegree ≤ d := by simpa using hP.1
  have h0 : P.eval 0 = 1 := hP.2.1
  have hinj : Function.Injective (Fin.cons (α := fun _ => ℂ) 0 x) :=
    Fin.cons_injective_of_injective (by rintro ⟨i,hi⟩; exact hne i hi) hx
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,eval_sub,eval_mul,eval_C,h0,mul_one,sub_self]
    | succ j =>
      rw [Fin.cons_succ,eval_sub,eval_mul,he,eval_prod]
      have hz : (factor (x j)).eval (x j) = 0 := by simp [factor,hne j]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero,sub_self]
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le ..)
      (max_le hd ((natDegree_C_mul_le ..).trans hdeg)))

/-- The only exceptional sampling hyperplane is 2 Σ 1/xᵢ = n. -/
theorem sampling_injective (x : Fin d → ℂ) (hx : Function.Injective x)
    (hne : ∀ i, x i ≠ 0) (hs : (n : ℂ) ≠ 2*∑ i, (x i)⁻¹)
    (f : ℂ[X]) (hf : V n d f) (he : ∀ i, f.eval (x i) = 0) : f = 0 := by
  have h := sampled_factorization x hx hne f hf.1 he
  have hder : f.derivative.eval 0 = f.eval 0 * (-∑ i, (x i)⁻¹) := by
    conv_lhs => rw [h]
    rw [derivative_C_mul,eval_mul,eval_C,(product_data x Finset.univ).2.2]
  have hc := ((V_eq_original n d f).mp hf).2
  rw [hder] at hc
  have hz : ((n : ℂ) - 2*∑ i, (x i)⁻¹) * f.eval 0 = 0 := by linear_combination hc
  have ht := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)
  rw [h,ht,map_zero,zero_mul]

end FQHEResearch.JainA08Interpolation
