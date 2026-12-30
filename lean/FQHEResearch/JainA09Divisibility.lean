import FQHEResearch.JainA09Slice
import Mathlib.Algebra.Polynomial.BigOperators

/-! Paper I, §27. An annihilated cluster coefficient gives one
power of a difference for each missing spectator degree. -/

open MvPolynomial
namespace FQHEResearch.JainA09Divisibility
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA09Slice

variable {N a b : ℕ} {T U : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem outside_factors (ho : o ∉ T) (f : P N)
    (h : ∀ d, coeff d (centerMap T o f) ≠ 0 → ∀ i ∈ T, b ≤ d i) :
    (∏ i ∈ T, diff o i ^ b) ∣ f := by
  have hd : (∏ i ∈ T, (X i : P N)^b) ∣ centerMap T o f := by
    rw [MvPolynomial.as_sum (centerMap T o f)]
    apply Finset.dvd_sum
    intro d hd
    rw [monomial_eq,Finsupp.prod_fintype]
    · apply dvd_mul_of_dvd_right
      apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T _ _ (Finset.subset_univ T))
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      exact pow_dvd_pow _ (h d (mem_support_iff.mp hd) i hi)
    · simp
  have hu := map_dvd (uncenterMap T o) hd
  rw [center_inverse,map_prod] at hu
  convert hu using 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ o := fun e => ho (e ▸ hi)
  rw [map_pow,uncenter_X,if_pos ⟨hi,hne⟩]
  rfl

open Polynomial in
theorem scaled_difference (i : Fin (N+1)) (hi : i ∈ U ↔ o ∉ U) :
    (offsetScale U (diff o i)).natDegree = 1 ∧ (offsetScale U (diff o i)).coeff 0 ≠ 0 := by
  have hx (j : Fin (N+1)) : (MvPolynomial.X j : P N) ≠ 0 := MvPolynomial.X_ne_zero _
  by_cases ho : o ∈ U
  · have h : i ∉ U := fun h => hi.mp h ho
    simp only [diff,map_sub,offsetScale,eval₂Hom_X',if_neg h,if_pos ho]
    constructor
    · rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_C_mul_X _ (hx o)]
      rw [natDegree_C,natDegree_C_mul_X _ (hx o)]
      decide
    · simp [hx]
  · have h := hi.mpr ho
    simp only [diff,map_sub,offsetScale,eval₂Hom_X',if_pos h,if_neg ho]
    constructor
    · rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_C_mul_X _ (hx i)]
      rw [natDegree_C,natDegree_C_mul_X _ (hx i)]
      decide
    · simp [hx]

open Polynomial in
theorem factor_width (h : ∀ i ∈ T, i ∈ U ↔ o ∉ U) (b : ℕ) :
    (offsetScale U (∏ i ∈ T, diff o i ^ b)).natDegree = T.card*b ∧
    (offsetScale U (∏ i ∈ T, diff o i ^ b)).coeff 0 ≠ 0 := by
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  rw [map_prod]
  simp only [map_pow]
  constructor
  · have hn (i) (hi : i ∈ T) : offsetScale U (diff o i) ≠ 0 := by
      intro hz
      have hh := (scaled_difference i (h i hi)).2
      rw [hz,Polynomial.coeff_zero] at hh
      contradiction
    rw [natDegree_prod _ _ (fun i hi => pow_ne_zero b (hn i hi))]
    calc
      _ = ∑ _i ∈ T, b := Finset.sum_congr rfl fun i hi => by
        rw [natDegree_pow,(scaled_difference i (h i hi)).1,mul_one]
      _ = _ := by simp
  · rw [coeff_zero_eq_eval_zero,Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (by rw [← coeff_zero_eq_eval_zero]; exact (scaled_difference i (h i hi)).2)

end FQHEResearch.JainA09Divisibility
