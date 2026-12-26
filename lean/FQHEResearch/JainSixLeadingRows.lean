import FQHEResearch.JainElectronicSaturation
import FQHEResearch.JainActualPartial

open scoped BigOperators
namespace FQHEResearch.JainSixLeadingRows
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainRowSaturation
open FQHEResearch.JainActualPartial
open FQHEResearch.JainRowDerivativeLoss

/-- Exact shifted six-particle minimum: subtracting one per
particle gives the original physical degree 15q+3. -/
theorem six_root_degree (q : ℕ) (hq : 1≤q) :
    rootAdjusted q 3=15*q+9 := by
  rw [rootAdjusted_minimum q 3 hq]
  norm_num [Finset.sum_range_succ,shiftedRow] <;> omega

/-- Actual saturated six-particle term forces every Vandermonde
copy to occupy exactly labels 0..5 and the real Slater rows to
fill 0..4 plus one of the duplicated boundary rows 5 or 6.
These are the original Eq18 shifted displacements. -/
theorem six_actual_saturation {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (π : Fin q→Equiv.Perm (Fin n×Bool)) (σ : Equiv.Perm (Fin n×Bool))
    (m : Fin n×Bool→ℕ) (hm : ∀ c,shiftedOutput π σ c=m c)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    (∀ f,exponentPrefixSet hn (π f)=Finset.range 6) ∧
    (∀ i<5,i∈rowPrefixSet hn σ) ∧
    ((rowPrefixSet hn σ\Finset.range 5).card=1) ∧
    (∀ i∈rowPrefixSet hn σ\Finset.range 5,i=5∨i=6) := by
  have hroot : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=rootAdjusted q 3 := by
    rwa [six_root_degree q hq]
  obtain ⟨hV,hS⟩ := matched_prefix_saturation hq hn π σ m hm hroot
  have hcard := rowPrefixSet_card hn σ
  have hh := even_prefix_rows 3 (by omega) (rowPrefixSet hn σ) hcard hS
  have hb := even_prefix_boundary 3 (by omega) (rowPrefixSet hn σ) hcard hS
  exact ⟨hV,hh.1,hb.1,hb.2⟩

/-- Actual two equal-shift row operators add to (M+2) times
multiplication by X^(j+1), so their span is constant/Euler.
This is the operator version of the original row basis change. -/
theorem paired_row_sum (t j : ℕ) (M : ℂ) (i : Fin (t+1)×Bool)
    (P : CPoly (t+1)) :
    shiftedRowOp (partialAt t) M (j+1) false i P+
      shiftedRowOp (partialAt t) M j true i P=
      MvPolynomial.C (M+2)*(MvPolynomial.X i)^(j+1)*P := by
  simp only [shiftedRowOp,Bool.false_eq_true,if_false,if_pos rfl,if_true,Nat.cast_add,Nat.cast_one]
  rw [← mul_add]
  have hC : MvPolynomial.C ((j:ℂ)+1)*P+
      MvPolynomial.C (M+1-(j:ℂ))*P=MvPolynomial.C (M+2)*P := by
    rw [← add_mul,← map_add]
    congr 1
    ring
  linear_combination (MvPolynomial.X i)^(j+1)*hC

/-- Each member of an equal-shift pair belongs to the span of
the multiplication row and Euler row with the literal coefficients.
j=0,1 are the two complete fibers; j=2 is the boundary pair. -/
theorem lower_row_euler (t j : ℕ) (M : ℂ) (i : Fin (t+1)×Bool)
    (P : CPoly (t+1)) :
    shiftedRowOp (partialAt t) M (j+1) false i P=
      MvPolynomial.C ((j:ℂ)+1)*(MvPolynomial.X i)^(j+1)*P+
        (MvPolynomial.X i)^(j+1)*(MvPolynomial.X i*partialAt t i P) := by
  simp only [shiftedRowOp,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one]
  ring

theorem upper_row_euler (t j : ℕ) (M : ℂ) (i : Fin (t+1)×Bool)
    (P : CPoly (t+1)) :
    shiftedRowOp (partialAt t) M j true i P=
      MvPolynomial.C (M+1-(j:ℂ))*(MvPolynomial.X i)^(j+1)*P-
        (MvPolynomial.X i)^(j+1)*(MvPolynomial.X i*partialAt t i P) := by
  simp only [shiftedRowOp,if_pos rfl,if_true]
  ring

/-- Actual saturated first row is ordinary derivative times the
one common particle shift X, as required by Eq18. -/
theorem first_row_derivative (t : ℕ) (M : ℂ) (i : Fin (t+1)×Bool)
    (P : CPoly (t+1)) :
    shiftedRowOp (partialAt t) M 0 false i P=MvPolynomial.X i*partialAt t i P := by
  simp [shiftedRowOp]

end FQHEResearch.JainSixLeadingRows
