import FQHEResearch.JainA05FiveFactor
import FQHEResearch.JainA05Closure
import FQHEResearch.JainA05LocalOrders

/-! Paper I, §10. Work with the alternating numerator of the
two-center residual. No rational function or division by a
center difference is needed. -/

open MvPolynomial
namespace FQHEResearch.JainA05DoubleImage
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02FiveShiftFactors (Eq14GroupedFactor)
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA05LocalOrders
open FQHEResearch.JainA05Closure
open FQHEResearch.JainA05FiveChart
open FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA05FiveFactor

variable {p : ℕ}

noncomputable def image (p : ℕ) : Submodule ℂ Ring3 where
  carrier := {F | ∃ Q : P 4, Delta 4^(p-1)*Q ∈ U 4 p ∧
    δ*rename double Q = Eq14GroupedFactor 2 1*F}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro F G ⟨Q,hQ,eQ⟩ ⟨R,hR,eR⟩
    refine ⟨Q+R,?_,?_⟩
    · rw [mul_add]
      exact Submodule.add_mem _ hQ hR
    · rw [map_add,mul_add,eQ,eR,mul_add]
  smul_mem' := by
    rintro a F ⟨Q,hQ,eQ⟩
    refine ⟨a • Q,?_,?_⟩
    · rw [mul_smul_comm]
      exact Submodule.smul_mem _ a hQ
    · rw [map_smul,mul_smul_comm,eQ,mul_smul_comm]

theorem scalar_cancel {F : Ring3} {b : ℂ} (hb : b ≠ 0) (h : b • F ∈ image p) :
    F ∈ image p := by
  have ht := (image p).smul_mem b⁻¹ h
  rwa [inv_smul_smul₀ hb] at ht

/-- The total power sum restricts to twice each center and one copy of y. -/
theorem total_mul (hp : 1 ≤ p) {F : Ring3} (h : F ∈ image p) :
    (2*x₁+2*x₂+y)*F ∈ image p := by
  obtain ⟨Q,hQ,eQ⟩ := h
  let g : P 4 := ∑ i, X i
  have hg (σ : Equiv.Perm (Fin 5)) : rename σ g = g := by
    unfold g
    rw [map_sum]
    simp only [rename_X]
    exact Equiv.sum_comp σ X
  have he : rename double g = 2*x₁+2*x₂+y := by
    unfold g
    rw [map_sum]
    simp only [rename_X,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change x₁+(x₁+(x₂+(x₂+y))) = _
    ring
  refine ⟨g*Q,?_,?_⟩
  · rw [mul_left_comm]
    exact U_symmetric_mul hp hQ g hg
  · rw [map_mul,he,mul_left_comm,eQ,mul_left_comm]

/-- Read out a normalized polynomial without constructing a
quotient by the five-particle Vandermonde explicitly. -/
theorem image_of_read (hp : 1 ≤ p) {f : P 4} (hf : f ∈ U 4 p)
    {F : Ring3} {b : ℂ} (hb : b ≠ 0)
    (he : ∀ u v, specialize u v δ * JainA05DoublePair.readTwo p u v f =
      b • specialize u v (δ^2 * lastFactor p * F)) : F ∈ image p := by
  obtain ⟨Q,hQ,_⟩ := K_division hp (U_le_K 4 p hp hf)
  rw [hQ] at hf
  let a : ℂ := ((p-1).factorial:ℂ)^2
  have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply scalar_cancel hb
  refine ⟨a • Q,?_,?_⟩
  · rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hf
  apply mul_left_cancel₀ (lastFactor_ne (p-1))
  apply specialize_ext
  intro u v
  have h := he u v
  rw [hQ,readTwo_divided,lastFactor_step hp,mul_assoc _ (Eq14GroupedFactor 2 1)] at h
  have hsm (r : ℂ) (G : Ring3) :
      specialize u v (r • G) = r • specialize u v G := by
    simp [MvPolynomial.smul_eq_C_mul,specialize]
  rw [map_smul,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    hsm,hsm,mul_left_comm _ δ]
  simp only [map_mul,specialize_last,mul_smul_comm] at h ⊢
  exact h

end FQHEResearch.JainA05DoubleImage
