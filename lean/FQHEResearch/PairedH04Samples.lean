import FQHEResearch.PairedH04Transfer
import FQHEResearch.PairedH04Probes

open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.PairedH01
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA01SpectatorTestSections
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspShiftedPowers
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainRDInternalCoordinates

open FQHEResearch.JainOriginalSixConstraint
open FQHEResearch.JainActualLocalFunctional
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainUnshiftedProjected

/-- At every interpolation sample the minimal seven-body slices
over all system sizes have a single pair of common RR, DD coordinates. -/
theorem sample_span (p q : ℕ) (hp : 0 < p) :
    ∃ x y : ℂ, ∀ k (hk : 1 ≤ k) (m : Block (k+3) false → ℕ),
      m (seventh (by omega : 4 ≤ k+3)) = 6*p+2 →
      ∃ a : ℂ, measureA k p m (stateVec k p q) = a*x ∧
        measureC k p m (stateVec k p q) = a*y := by
  obtain ⟨U,hU⟩ := seven_rank p (q+1) hp (by omega)
  refine ⟨(A p U:ℂ),(C p U:ℂ),?_⟩
  intro k hk m hm
  have hQ := nativeResidual_spec k (q+1)
  have hn : nativeResidual k (q+1) ≠ 0 := by
    intro hz
    exact native_polynomial_ne_zero k (q+1) (by omega)
      (by rw [shifted_eq_particleMonomial_mul,hQ,hz,mul_zero,mul_zero])
  have he : shiftedSpectator m (seventh (by omega : 4 ≤ k+3)) = 6*p+3 := by
    change m _ + 1 = _
    rw [hm]
  obtain ⟨a,ha⟩ := hU (k+3) (by omega) _ hn hQ (shiftedSpectator m) he
  have h (s t : Bool) : coeffW k p m s t (stateVec k p q) =
      (normScale k p q:ℂ) * (a:ℂ) * ((MvPolynomial.coeff (shifted16 p s t) U:ℝ):ℂ) := by
    rw [coeffW_value,← physical_slice_coeff _ _ hp _ _ s t]
    unfold commonP
    rw [ha,MvPolynomial.coeff_smul,smul_eq_mul]
    push_cast
    ring
  refine ⟨(normScale k p q:ℂ)*a,h false false,?_⟩
  simp only [measureC,measureA,C,A,coeffL,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,smul_eq_mul,h,LinearMap.coe_mk,AddHom.coe_mk]
  push_cast
  ring

theorem calibrate (p q : ℕ) (hp : 0 < p) (x y : ℂ)
    (h : ∀ m : Block 5 false → ℕ, m (seventh (by decide : 4 ≤ 5)) = 6*p+2 →
      ∃ a : ℂ, measureA 2 p m (stateVec 2 p q) = a*x ∧
        measureC 2 p m (stateVec 2 p q) = a*y) : y = 12*x := by
  let v := outerProbe 1 0 (by decide)
  let w := stateVec 2 p q
  have hz : y * weightedPrefix 1 p false false v w =
      x * weightedPrefix 1 p true true v w := by
    simp only [weightedPrefix,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases he : outerWeight p v z = 0
    · simp [he]
    · obtain ⟨a,h₁,h₂⟩ := h _ (probe_seventh 1 p 0 (by decide) z he)
      rw [prefixCoeff_A,prefixCoeff_C_state 2 p q hp, h₁,h₂]
      ring
  obtain ⟨ha,_,hc⟩ := probe_sections 1 p 0 hp (by decide)
  dsimp only at ha hc
  dsimp only [w,v] at hz
  rw [← section_eval _ _ hp,← section_eval _ _ hp,ha,hc] at hz
  simp only [Polynomial.eval_mul,Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C,pow_zero,mul_one] at hz
  have hne : physicalParameter q ≠ 0 := by
    rw [← physicalParameter_eq]
    exact_mod_cast (show parameter ((q+1:ℕ):ℝ) ≠ 0 by unfold parameter; positivity)
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  linear_combination hz

end FQHEResearch.PairedH04
