import FQHEResearch.JainA02AllHigher
import FQHEResearch.JainFourCommonFlux

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FourSpan
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainFourCommonFlux
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainActualSubsetDegree

/-- Actual Eq3 monic four-particle normalized family: the quotient
is an actual polynomial and q ranges over every positive integer. -/
noncomputable def W4 (p:ℕ) : Submodule ℂ (P 3) :=
  Submodule.span ℂ {F|∃ (q:ℕ) (Q:P 3),0<q ∧ nativeFour q=Delta 3^(q-1)*Q ∧
    F=(fourRootL p (Delta 3^(p-1)*Q))⁻¹•(Delta 3^(p-1)*Q)}

theorem W4_eq_Z4 (p:ℕ) (hp:0<p) : W4 p=Z4 p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro F ⟨q,Q,hq,hQ,rfl⟩
    exact (Z4 p).smul_mem _ (four_common_flux p q hp hq Q hQ).1
  · obtain ⟨Q,hQ⟩:=four_quotient_exists p
    have hm : (fourRootL p (Delta 3^(p-1)*Q))⁻¹•(Delta 3^(p-1)*Q)∈W4 p :=
      Submodule.subset_span ⟨p,Q,hp,hQ,rfl⟩
    have he: (fourRootL p (Delta 3^(p-1)*Q))⁻¹•(Delta 3^(p-1)*Q)=
        (fourRootL p (nativeFour p))⁻¹•nativeFour p := (four_monic_common p p hp hp Q hQ).2
    rw [he] at hm
    have hn := (W4 p).smul_mem (fourRootL p (nativeFour p)) hm
    rw [smul_smul,mul_inv_cancel₀ (fourRootL_ne p hp),one_smul] at hn
    rw [← (four_eq_line p hp).1]
    rintro F ⟨c,rfl⟩
    exact (W4 p).smul_mem c hn

theorem W4_finrank (p:ℕ) (hp:0<p) : Module.finrank ℂ (W4 p)=1 := by
  rw [W4_eq_Z4 p hp,(four_eq_line p hp).2]

theorem original_four_Eq13 (p:ℕ) (hp:0<p) (g:ℕ→ℝ) (hg:∀ j,2≤j→j≤5→0<g j)
    (f:FluxSpace 3 (p*3)) :
    f.val∈W4 p ↔
      (∀ σ:Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val) ∧ H0 p g (physicalEquiv _ _ f)=0 := by
  rw [W4_eq_Z4 p hp,physical_four_iff p g hg f]

/-- No higher than four-particle subset exists at this actual
boundary, so all additional higher-channel tests are vacuous. -/
theorem original_four_all_higher_empty (p:ℕ) (f:FluxSpace 3 (p*3))
    (S:Finset (Fin 4)) (hS:5≤S.card) :
    lowProjector S (subsetMinimum p S.card-S.card) (physicalEquiv _ _ f)=0 := by
  have hc:S.card≤4:=by simpa using Finset.card_le_univ S
  omega

end FQHEResearch.JainA02FourSpan
