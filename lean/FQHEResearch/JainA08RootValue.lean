import FQHEResearch.JainA08Original
import FQHEResearch.JainA08RootLabel

/-! Paper I, §24. The actual projected family has a nonzero labelled
root coefficient. Remove the X² factor in the section convention of A03. -/

open MvPolynomial
namespace FQHEResearch.JainA08RootValue
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Original
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainFourCommonFlux
open FQHEResearch.JainActualPartial
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainLocalTransfer

theorem parameter_ne (q : ℕ) : physicalParameter q ≠ 0 := by
  rw [← physicalParameter_eq]
  exact_mod_cast (show parameter ((q+1:ℕ):ℝ) ≠ 0 by unfold parameter; positivity)

theorem hatState_root (k p q : ℕ) (hp : 1 ≤ p) :
    MvPolynomial.coeff (rootLabel (count_eq k) p)
      (particleComplexEquiv (k+2) (hatState k p q)) = (physicalParameter q)^2 := by
  have hc := rootLabel_coeff (k+1) p (hatState k p q)
  refine hc.trans ?_
  let P := (orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)
  have hn : rootCoeff (k+1) p P ≠ 0 :=
    actual_any_target_root_ne k p (q+1) hp (by omega) _ (nativeResidual_spec k (q+1))
  rw [hatState,MvPolynomial.coeff_smul,smul_eq_mul,MvPolynomial.coeff_map]
  change ((parameter ((q+1:ℕ):ℝ)^2 / rootCoeff (k+1) p P : ℝ) : ℂ) *
    (rootCoeff (k+1) p P : ℂ) = _
  rw [← Complex.ofReal_mul,div_mul_cancel₀ _ hn,Complex.ofReal_pow,physicalParameter_eq]

/-- The states Y(q+1) of Eq. (3), in the same coordinates as the squeezed space. -/
noncomputable def projected (k p q : ℕ) (hp : 1 ≤ p) :
    squeezedSinglets (count_eq k) p := by
  refine ⟨((physicalParameter q)^2)⁻¹ • particleComplexEquiv (k+2) (hatState k p q),?_⟩
  apply Submodule.smul_mem
  rw [(original_squeezing p (count_eq k) (by omega) hp).1]
  change hatState k p q ∈ Zpair k p
  rw [← (original_W_eq_Z k p hp).1]
  exact Submodule.subset_span (Set.mem_range_self q)

theorem projected_root (k p q : ℕ) (hp : 1 ≤ p) :
    MvPolynomial.coeff (rootLabel (count_eq k) p) (projected k p q hp).val = 1 := by
  simp only [projected,MvPolynomial.coeff_smul,smul_eq_mul,hatState_root k p q hp]
  exact inv_mul_cancel₀ (pow_ne_zero _ (parameter_ne q))

theorem nativeFour_root (p : ℕ) (hp : 1 ≤ p) :
    MvPolynomial.coeff (rootLabel (m := 4) (n := 2) rfl p) (nativeFour p) ≠ 0 := by
  have he := rootLabel_coeff 0 p ((particleComplexEquiv 1).symm (nativeFour p))
  rw [AlgEquiv.apply_symm_apply] at he
  exact ne_of_eq_of_ne he (fourRootL_ne p hp)

end FQHEResearch.JainA08RootValue
