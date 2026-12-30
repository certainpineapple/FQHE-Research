import FQHEResearch.JainA05RankStabilityNative
import FQHEResearch.JainA05DetectorSplit

/-! Paper I, §27. The eight-particle a₀₀ coefficient survives the
extraction of a six-particle polynomial in the full row space. -/

open MvPolynomial
namespace FQHEResearch.JainA09Eight
open FQHEResearch
open JainA05RankStability.Exterior JainA05Detector JainA02RelativeIdeal
open JainA01LocalRieszDirection JainA01OriginalLocalBinding JainA01OriginalHamiltonian
open JainA02ActualCurve JainCalibrationActual JainLocalTransfer JainPhysicalCalibration
open JainProjectedCoefficient JainActualPartial JainOrderedParticle JainUnshiftedProjected
open JainElectronicGlobalChain

variable {p : ℕ}

noncomputable def index8 (p : ℕ) : Exp 7 :=
  Finsupp.mapDomain (particleEquiv 4) (exponentVector (eq16Eight p false false))

set_option maxHeartbeats 500000 in
theorem native_eight_ne (hp : 1 ≤ p) :
    coeff (index8 p) (physicalNative 1 p) ≠ 0 := by
  let F := unshiftedProjectedPolynomial 4 p (physicalM 4 p)
  have hv := physicalV_exact p p hp hp _ (nativeResidual_spec 1 p)
  rw [← nativeResidual_spec 1 p] at hv
  have he : parameter (p:ℝ)^2 * (coeff8 p F false false / rootCoeff 2 p F) =
      parameter (p:ℝ)^2 := by
    have hh := congrArg Prod.fst hv
    exact hh
  have hn : coeff8 p F false false ≠ 0 := by
    intro h
    rw [h,zero_div,mul_zero] at he
    exact (show 0 < parameter (p:ℝ)^2 by unfold parameter; positivity).ne he
  unfold index8 physicalNative particleComplexEquiv
  rw [renameEquiv_apply,coeff_rename_exact,coeff_map]
  change (↑(coeff8 p F false false) : ℂ) ≠ 0
  exact_mod_cast hn

def firstSix : Split 7 1 5 :=
  (finSumFinEquiv (m:=6) (n:=2)).symm.trans (Equiv.sumComm _ _)

theorem first_six_label (p : ℕ) :
    restrictExp (inIdx firstSix) (index8 p) = label16 p false false := by
  ext i
  have hi : inIdx firstSix i = particleEquiv 4 ((particleEquiv 4).symm (inIdx firstSix i)) :=
    ((particleEquiv 4).apply_symm_apply _).symm
  change Finsupp.mapDomain (particleEquiv 4) (exponentVector (eq16Eight p false false))
    (inIdx firstSix i) = _
  rw [hi,Finsupp.mapDomain_apply (particleEquiv 4).injective]
  fin_cases i <;> rfl

theorem eight_witness (hp : 1 ≤ p) :
    ∃ f ∈ Ugrade 5 p (sixCut p), coeff (label16 p false false) f ≠ 0 := by
  let d := restrictExp (outIdx firstSix) (index8 p)
  let g := coefficient firstSix d (physicalNative 1 p)
  refine ⟨homogeneousComponent (sixCut p) g,
    component_U (sixCut p) hp (physicalNative_coefficient (k:=1) firstSix d hp),?_⟩
  have he : (label16 p false false).degree = sixCut p :=
    (degree_eq_sum _).trans (label16_degree p hp _ _)
  rw [coeff_homogeneousComponent,if_pos he]
  have hn := native_eight_ne hp
  rw [coeff_separate firstSix,first_six_label] at hn
  exact hn

end FQHEResearch.JainA09Eight
