import FQHEResearch.JainA08Forward
import FQHEResearch.JainA02FourSpan

/-! Paper I, §21. Recover the orbital support from A02. The four-body
boundary uses only the pair inequality and the one-dimensional line. -/

open MvPolynomial
namespace FQHEResearch.JainA08Reverse
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02AllHigher
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02GlobalSinglet
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainActualPartial

theorem four_le_squeezed (p : ℕ) (hp : 1 ≤ p) :
    Z4 p ≤ squeezedSinglets (n := 2) (N := 3) rfl p := by
  intro f hf
  have hz : AlgebraicZero 2 p f := hf
  refine mem_of_orders rfl (by decide) hp hz.parity hz.fluxDegree ?_ ?_ ?_
  · rw [← (four_eq_line p hp).1] at hf
    obtain ⟨c,rfl⟩ := hf
    change globalRaise (c • nativeFour p) = 0
    rw [Algebra.smul_def]
    change globalRaise (C c * nativeFour p) = 0
    rw [globalRaise_C_mul,nativeFour_raise,mul_zero]
  · rw [← (four_eq_line p hp).1] at hf
    obtain ⟨c,rfl⟩ := hf
    change vectorField Finset.univ 1 (c • nativeFour p) =
      C ((2 * (p*3) : ℕ) : ℂ) * (c • nativeFour p)
    rw [Algebra.smul_def]
    change vectorField Finset.univ 1 (C c * nativeFour p) =
      C ((2 * (p*3) : ℕ) : ℂ) * (C c * nativeFour p)
    rw [vector_C_mul]
    change C c * globalEuler (nativeFour p) = _
    rw [nativeFour_euler,mul_left_comm]
  · intro S hS hsn o ho
    have hs : S.card = 2 := by omega
    have h2 : subsetMinimum p S.card - S.card = p-1 := by
      simp [hs,subsetMinimum,JainRowSaturation.shiftedRow,Finset.sum_range_succ]
    rw [h2]
    exact hz.cluster2 S o hs ho

theorem closed_le_squeezed (k p : ℕ) (hp : 1 ≤ p) :
    Z k p ≤ squeezedSinglets (count_eq k) p := by
  intro f hf
  have hz : AlgebraicZero (k+3) p f := hf
  have hW : (particleComplexEquiv (k+2)).symm f ∈ W k p := by
    rw [(original_W_eq_Z k p hp).1]
    change particleComplexEquiv (k+2) ((particleComplexEquiv (k+2)).symm f) ∈ Z k p
    rwa [AlgEquiv.apply_symm_apply]
  refine mem_of_orders (count_eq k) (by omega) hp hz.parity hz.fluxDegree ?_ ?_ ?_
  · have he := all_W_raise_zero k p _ hW
    rwa [AlgEquiv.apply_symm_apply] at he
  · have he := all_W_Euler k p hp _ hW
    rwa [AlgEquiv.apply_symm_apply] at he
  · intro S hS _ o ho
    have hc := W_all_relative k p hp _ hW S o ho hS
    rwa [AlgEquiv.apply_symm_apply] at hc

end FQHEResearch.JainA08Reverse
