import FQHEResearch.JainA02FourCompletion
import FQHEResearch.JainA01LowerFlux
import FQHEResearch.JainAnyTargetActual

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainFourCommonFlux
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02TargetFlux
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainA02CollapseDegree
open FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA01LowerFlux

theorem four_quotient_exists (q : ℕ) : ∃ Q : P 3,nativeFour q=Delta 3^(q-1)*Q := by
  obtain ⟨Q,hQ⟩:=actual_unshifted_vandermonde_dvd 1 q (physicalM 2 q)
  refine ⟨particleComplexEquiv 1 (MvPolynomial.map Complex.ofRealHom Q),?_⟩
  unfold nativeFour
  rw [hQ,map_mul,map_pow,map_mul,map_pow,actual_Delta_transport]

theorem four_common_flux (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : P 3)
    (hQ : nativeFour q=Delta 3^(q-1)*Q) :
    Delta 3^(p-1)*Q∈Z4 p ∧ Delta 3^(p-1)*Q≠0 := by
  letI : NoZeroDivisors (P 3):=FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hn : Q≠0 := by
    intro hz
    exact nativeFour_ne q hq (by rw [hQ,hz,mul_zero])
  have hpQ (c : Fin 4) : MvPolynomial.degreeOf c Q≤3 := by
    have h:=native_transport_degree 1 q c
    change MvPolynomial.degreeOf c (nativeFour q)≤q*3 at h
    rw [hQ,degree_mul_exact c _ _ (pow_ne_zero _ (Delta_ne _)) hn,
      degree_pow_exact c _ (Delta_ne _),Delta_coordinate_degree] at h
    exact residual_degree_arithmetic 2 q _ (by decide) hq h
  have hsym := quotient_symmetric 3 q _ _ hQ (nativeFour_mem q hq).parity
  refine ⟨?_,mul_ne_zero (pow_ne_zero _ (Delta_ne _)) hn⟩
  change AlgebraicZero 2 p _
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro σ
    rw [map_mul,map_pow,Delta_rename,mul_pow,hsym,mul_assoc]
  · intro i
    have h:=MvPolynomial.degreeOf_mul_le i (Delta 3^(p-1)) Q
    rw [degree_pow_exact i _ (Delta_ne _),Delta_coordinate_degree] at h
    have hd:=hpQ i
    change MvPolynomial.degreeOf i (Delta 3^(p-1)*Q)≤p*3
    omega
  all_goals
    intro S o hS ho
    have hO:=actual_native_cluster (t:=1) hq (physicalM 2 q) S o ho (by omega) (by omega)
    change nativeFour q∈relativeIdeal o S (physicalCut q S.card) at hO
    have hR:=quotient_relative_order S o ho _ _ hQ hO
    have hD:=Delta_pow_relative_order S o ho (p-1)
    have h:=relative_mul S o _ _ _ _ hD hR
    rw [cut_remultiply q p S.card hq hp (by omega) (by omega)] at h
    simpa [physicalCut,hS] using h

noncomputable def fourRootL (p : ℕ) : P 3→ₗ[ℂ]ℂ where
  toFun F:=MvPolynomial.coeff
    (exponentVector (physicalExponentP p (fun _ : Fin 2=>false)))
    ((particleComplexEquiv 1).symm F)
  map_add' _ _:=by rw [map_add,MvPolynomial.coeff_add]
  map_smul' _ _:=by rw [map_smul,MvPolynomial.coeff_smul]; rfl

theorem fourRootL_native (p : ℕ) (hp : 0<p) :
    fourRootL p (nativeFour p)=
      ((physicalM 2 p+2)*(4*(p:ℝ)^2*(2*(p:ℝ)+1)):ℝ) := by
  change MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ : Fin 2=>false)))
    ((particleComplexEquiv 1).symm (nativeFour p))=_
  rw [nativeFour,AlgEquiv.symm_apply_apply,MvPolynomial.coeff_map]
  have h:=ordinary_coeff_targetP (k:=0) hp
    (unshiftedProjectedPolynomial 2 p (physicalM 2 p)) (fun _=>false)
  have hw : physicalWord (fun _ : Fin 2=>false)=(fun _=>true):=by
    funext i
    have hi : ¬ (0 < i.val ∧ i.val < 1) := by omega
    have ha : active 0 i=false := by unfold active; exact decide_eq_false hi
    simp only [physicalWord,ha,Bool.false_eq_true,if_false]
  rw [hw,← shifted_eq_particleMonomial_mul,four_native_root p hp] at h
  exact congrArg (fun r:ℝ=>(r:ℂ)) h

theorem fourRootL_ne (p : ℕ) (hp : 0<p) :
    fourRootL p (nativeFour p)≠0 := by
  rw [fourRootL_native p hp]
  have hpR : 0<(p:ℝ):=by exact_mod_cast hp
  have h : 0<(physicalM 2 p+2)*(4*(p:ℝ)^2*(2*(p:ℝ)+1)):=by
    have hM : 0<physicalM 2 p+2 := by
      unfold physicalM
      norm_num
      linarith
    have hlast : 0<2*(p:ℝ)+1 := by linarith
    exact mul_pos hM (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos hpR 2)) hlast)
  exact fun hz=>(ne_of_gt h) (Complex.ofReal_injective (by simpa using hz))

/-- Every q-remultiplied physical vector belongs to the same p
line and has nonzero actual root, hence its monic state is identical
to the monic p-native physical state (no fitted normalization). -/
theorem four_monic_common (p q : ℕ) (hp : 0<p) (hq : 0<q) (Q : P 3)
    (hQ : nativeFour q=Delta 3^(q-1)*Q) :
    let F:=Delta 3^(p-1)*Q
    fourRootL p F≠0 ∧
      (fourRootL p F)⁻¹ • F=(fourRootL p (nativeFour p))⁻¹ • nativeFour p := by
  dsimp only
  obtain ⟨hmem,hne⟩:=four_common_flux p q hp hq Q hQ
  rw [← (four_eq_line p hp).1] at hmem
  obtain ⟨c,hc⟩:=hmem
  change c • nativeFour p=Delta 3^(p-1)*Q at hc
  have hcn : c≠0:=by intro hz; exact hne (by rw [← hc,hz,zero_smul])
  rw [← hc,map_smul,smul_eq_mul]
  refine ⟨mul_ne_zero hcn (fourRootL_ne p hp),?_⟩
  rw [smul_smul]
  congr 1
  field_simp [hcn,fourRootL_ne p hp]

theorem four_lower_flux_no_zero (p m : ℕ) (hp : 0<p) (hm : m<p*3)
    (g : ℕ→ℝ) (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace 3 m)
    (hpar : ∀ σ : Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val)
    (hz : H0 p g (physicalEquiv _ _ f)=0) : f=0 := by
  apply lower_flux_no_zero hm g hg (((2*(p*3):ℕ):ℂ)) _ f hpar hz
  intro F hparF hzF
  obtain ⟨c,hc⟩:=(four_physical_unique p hp g hg F).mp ⟨hparF,hzF⟩
  rw [← hc,Algebra.smul_def]
  change globalEuler (C c*nativeFour p)=_
  rw [show globalEuler (C c*nativeFour p)=C c*globalEuler (nativeFour p) from
      vector_C_mul _ _ _ _,nativeFour_euler]
  exact mul_left_comm _ _ _

end FQHEResearch.JainFourCommonFlux
