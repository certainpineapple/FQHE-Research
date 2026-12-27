import FQHEResearch.JainA08Interpolation
import FQHEResearch.JainA08RootValue
import FQHEResearch.JainA02OriginalEq4

/-! Paper I, §24. No choice of d distinct physical parameters lies on
the exceptional sampling hyperplane. The dual of the projected space
therefore separates the same d points. -/

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA08PhysicalSampling
open FQHEResearch.JainA08Interpolation
open FQHEResearch.JainA08RootValue
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02OriginalEq13

theorem physical_nonexceptional (k : ℕ) (q : Fin ((k+4)/2) → ℕ) :
    ((k+3 : ℕ) : ℂ) ≠ 2 * ∑ i, (physicalParameter (q i))⁻¹ := by
  let t := fun i => parameter ((q i + 1:ℕ):ℝ)
  have ht (i) : (t i)⁻¹ ≤ (1:ℝ)/3 := by
    have h : 3 ≤ t i := by
      unfold t parameter
      exact le_add_of_nonneg_right (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have hu : ∑ i, (t i)⁻¹ ≤ (((k+4)/2 : ℕ) : ℝ) * (1/3) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  have hk : (2 : ℝ) * (((k+4)/2 : ℕ) : ℝ) ≤ (k:ℝ)+4 := by
    exact_mod_cast (show 2*((k+4)/2) ≤ k+4 by omega)
  have hl : (2:ℝ)*∑ i, (t i)⁻¹ < ((k+3:ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht' (i) : physicalParameter (q i) = (t i : ℂ) := (physicalParameter_eq _).symm
  simp only [ht']
  exact_mod_cast (ne_of_gt hl)

theorem sample_dual (k p : ℕ) (hp : 1 ≤ p)
    (q : Fin ((k+4)/2) → ℕ) (hq : Function.Injective q)
    (L : W k p →ₗ[ℂ] ℂ) (hL : ∀ i, L (stateVec k p (q i)) = 0) : L = 0 := by
  have he : ∀ i, (measuredSection k p hp L).val.eval (physicalParameter (q i)) = 0 :=
    fun i => (measuredSection_eval k p hp L _).trans (hL i)
  have hf := sampling_injective (physicalParameter ∘ q) (physicalParameter_injective.comp hq)
    (fun i => parameter_ne (q i)) (physical_nonexceptional k q)
    _ (measuredSection k p hp L).prop he
  apply measuredLinear_injective k p hp
  rw [map_zero]
  exact Subtype.ext hf

end FQHEResearch.JainA08PhysicalSampling
