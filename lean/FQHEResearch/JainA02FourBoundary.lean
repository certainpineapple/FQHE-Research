import FQHEResearch.JainA02OriginalSinglet
import FQHEResearch.JainElectronicNativeNormalization

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02TargetStatistics
open FQHEResearch.JainA02TargetFlux
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02GlobalSinglet
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainActualPartial
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainLocalTransfer

/-- The four-particle actual coefficient includes the common nonzero
factor M+2 and the two-endpoint polynomial stated at original L395. -/
theorem four_native_root (q : ℕ) (hq : 0<q) :
    MvPolynomial.coeff (exponentVector (requestedExponent q (fun _ : Fin 2=>true)))
      (shiftedProjectedPolynomial 2 q (physicalM 2 q)) =
      (physicalM 2 q+2)*(4*(q:ℝ)^2*(2*(q:ℝ)+1)) := by
  rw [actual_coefficient_native_rows 0 q hq (fun _=>true) rfl rfl]
  simp only [nativeRowProduct,leftRow,commonFactor,pow_one]
  unfold parameter
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  field_simp [hqR]
  <;> ring

noncomputable def nativeFour (p : ℕ) : P 3 :=
  particleComplexEquiv 1 (MvPolynomial.map Complex.ofRealHom
    (unshiftedProjectedPolynomial 2 p (physicalM 2 p)))

theorem nativeFour_ne (p : ℕ) (hp : 0<p) : nativeFour p≠0 := by
  intro hz
  have hmap : MvPolynomial.map Complex.ofRealHom
    (unshiftedProjectedPolynomial 2 p (physicalM 2 p))=0 :=
    (particleComplexEquiv 1).injective (by simpa only [nativeFour,map_zero] using hz)
  have hun : unshiftedProjectedPolynomial 2 p (physicalM 2 p)=0 := by
    ext d
    have h:=congrArg (MvPolynomial.coeff d) hmap
    rw [MvPolynomial.coeff_map,MvPolynomial.coeff_zero] at h
    apply Complex.ofReal_injective
    simpa using h
  have hr := four_native_root p hp
  rw [shifted_eq_particleMonomial_mul,hun,mul_zero,MvPolynomial.coeff_zero] at hr
  have hpR : 0<(p:ℝ):=by exact_mod_cast hp
  have hc : 0<(physicalM 2 p+2)*(4*(p:ℝ)^2*(2*(p:ℝ)+1)) := by
    have hM : 0<physicalM 2 p+2 := by
      unfold physicalM
      norm_num
      linarith
    have hlast : 0<2*(p:ℝ)+1 := by linarith
    exact mul_pos hM (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos hpR 2)) hlast)
  exact (ne_of_gt hc) hr.symm

noncomputable def Z4 (p:ℕ) : Submodule ℂ (P 3) :=
  algebraicZeroSpace 3 2 p rfl

theorem nativeFour_mem (p : ℕ) (hp : 0<p) : nativeFour p∈Z4 p := by
  change AlgebraicZero 2 p (nativeFour p)
  refine ⟨rfl,native_parity_transport 1 p hp _,?_,?_,?_,?_,?_⟩
  · intro c
    exact native_transport_degree 1 p c
  all_goals
    intro S o hS ho
    have h:=actual_native_cluster (t:=1) hp (physicalM 2 p) S o ho (by omega) (by omega)
    simpa [nativeFour,physicalCut,hS] using h

theorem nativeFour_raise (p : ℕ) :
    FQHEResearch.JainA02GlobalRaise.globalRaise (nativeFour p)=0 :=
  actual_unshifted_raising_zero 1 p (physicalM 2 p)

theorem nativeFour_euler (p : ℕ) :
    FQHEResearch.JainA02OriginalSinglet.globalEuler (nativeFour p)=
      C (((2*(p*3):ℕ):ℂ)) * nativeFour p := by
  simpa [nativeFour,FQHEResearch.JainA02OriginalSinglet.globalEuler] using
    actual_native_euler 1 p (physicalM 2 p)

theorem four_upper (p : ℕ) (hp : 0<p) : Module.finrank ℂ (Z4 p)≤1 :=
  algebraic_zero_finrank_upper 3 2 p rfl (by decide) hp

/-- Literal physical equivalence at four particles and flux 3p. -/
theorem physical_four_iff (p : ℕ) (g : ℕ→ℝ) (hg : ∀ j,2≤j→j≤5→0<g j)
    (f : FluxSpace 3 (p*3)) :
    f.val∈Z4 p ↔
      (∀ σ : Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val) ∧
      H0 p g (physicalEquiv _ _ f)=0 := by
  constructor
  · intro h
    refine ⟨h.parity,?_⟩
    apply (H0_relative_iff p g hg f).mpr
    intro S hS o ho
    have hh : 2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
    have hcase : S.card=2∨S.card=3∨S.card=4∨S.card=5:=by omega
    rcases hcase with hs|hs|hs|hs
    · simpa [cutoff,hs] using h.cluster2 S o hs ho
    · simpa [cutoff,hs] using h.cluster3 S o hs ho
    · simpa [cutoff,hs] using h.cluster4 S o hs ho
    · simpa [cutoff,hs] using h.cluster5 S o hs ho
  · rintro ⟨hpar,hker⟩
    exact physical_zero_algebraic (N:=3) (n:=2) rfl g hg f hpar hker

end FQHEResearch.JainA02FourBoundary
