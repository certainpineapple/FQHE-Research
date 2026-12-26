import FQHEResearch.JainA02TargetStatistics
import FQHEResearch.JainActualProjectedExtrema

open scoped BigOperators
namespace FQHEResearch.JainA02TargetFlux
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02DegreeBudget
open FQHEResearch.JainA02CollapseDegree
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient

theorem native_unshifted_degree (n q : ℕ) (hn : 0<n) (c : Fin n×Bool) :
    MvPolynomial.degreeOf c (unshiftedProjectedPolynomial n q (physicalM n q))≤
      q*(2*n-1)+n-2 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hd' := MvPolynomial.mem_support_iff.mp hd
  have h:=coeff_shifted_unshifted n q (physicalM n q) (fun i=>d i)
  have he : exponentVector (fun i=>d i)=d := by ext i; rfl
  rw [he] at h
  have hnon : MvPolynomial.coeff (exponentVector (fun i=>d i+1)) (shiftedProjectedPolynomial n q (physicalM n q))≠0 := by rw [h]; exact hd'
  have hb:=actual_coordinate_max n q hn c _ hnon
  change d c+1≤q*(2*n-1)+n-1 at hb
  omega

theorem ofReal_degree_le {I : Type*} [DecidableEq I] (F : MvPolynomial I ℝ) (i : I) (B : ℕ)
    (h : MvPolynomial.degreeOf i F≤B) :
    MvPolynomial.degreeOf i (MvPolynomial.map Complex.ofRealHom F)≤B := by
  rw [MvPolynomial.degreeOf_le_iff] at h ⊢
  intro d hd
  apply h d
  apply MvPolynomial.mem_support_iff.mpr
  have hd' := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_map] at hd'
  exact fun hz=>hd' (by rw [hz,map_zero])

theorem native_transport_degree (t q : ℕ) (c : Fin (2*t+1+1)) :
    MvPolynomial.degreeOf c
      (particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom
        (unshiftedProjectedPolynomial (t+1) q (physicalM (t+1) q))))≤
      q*(2*(t+1)-1)+(t+1)-2 := by
  obtain ⟨i,rfl⟩:=(particleEquiv (t+1)).surjective c
  rw [particleComplexEquiv,MvPolynomial.renameEquiv_apply]
  let F := MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q (physicalM (t+1) q))
  have hdeg : MvPolynomial.degreeOf ((particleEquiv (t+1)) i) (MvPolynomial.rename (particleEquiv (t+1)) F)=
      MvPolynomial.degreeOf i F := MvPolynomial.degreeOf_rename_of_injective (particleEquiv (t+1)).injective i
  exact hdeg.trans_le (ofReal_degree_le _ _ _ (native_unshifted_degree _ _ (by omega) _))

theorem native_residual_degree (k q : ℕ) (hq : 0<q) (c : Fin (2*(k+2)+1+1)) :
    MvPolynomial.degreeOf c
      (particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q)))≤3*(k+3)-3 := by
  let Q:=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q))
  by_cases hQ : Q=0
  · change MvPolynomial.degreeOf c Q≤_
    simp [hQ]
  letI : NoZeroDivisors (P (2*(k+2)+1)) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have h:=native_transport_degree (k+2) q c
  rw [native_residual_transport,degree_mul_exact c _ _ (pow_ne_zero _ (Delta_ne _)) hQ,
    degree_pow_exact c _ (Delta_ne _),Delta_coordinate_degree] at h
  change _+MvPolynomial.degreeOf c Q≤_ at h
  change MvPolynomial.degreeOf c Q≤_
  have hq' : q=q-1+1:=by omega
  have he : q*(2*(k+3)-1)=(q-1)*(2*(k+3)-1)+(2*(k+3)-1):=by nth_rewrite 1 [hq']; ring
  have hN : 2*(k+2)+1=2*(k+3)-1:=by omega
  rw [show (q-1)*(2*(k+2)+1)=(q-1)*(2*(k+3)-1) by rw [hN]] at h
  change (q-1)*(2*(k+3)-1)+MvPolynomial.degreeOf c Q≤q*(2*(k+3)-1)+(k+3)-2 at h
  exact residual_degree_arithmetic (k+3) q _ (by omega) (by omega) h

set_option maxHeartbeats 600000 in
/-- Actual normalized target polynomial respects sphere flux
M_p, via exact native quotient degree and target Delta power.
The common scalar normalization cannot increase degree. -/
theorem hatState_flux (k p q : ℕ) (hp : 0<p) (c : Fin (2*(k+2)+1+1)) :
    MvPolynomial.degreeOf c (particleComplexEquiv (k+2) (hatState k p q))≤
      p*(2*(k+3)-1)+(k+3)-2 := by
  unfold hatState
  simp only [map_smul,map_mul,map_pow,actual_Delta_transport]
  let a : ℂ := (((JainLocalTransfer.parameter ((q+1:ℕ):ℝ))^2 /
    JainCalibrationActual.rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)):ℝ):ℂ)
  let Q : P (2*(k+2)+1) := particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k (q+1)))
  change MvPolynomial.degreeOf c (a • (Delta (2*(k+2)+1)^(p-1)*Q))≤_
  rw [Algebra.smul_def]
  change MvPolynomial.degreeOf c (MvPolynomial.C a*(Delta (2*(k+2)+1)^(p-1)*Q))≤_
  have hC:=MvPolynomial.degreeOf_mul_le c (MvPolynomial.C a : P (2*(k+2)+1)) (Delta (2*(k+2)+1)^(p-1)*Q)
  rw [MvPolynomial.degreeOf_C,zero_add] at hC
  apply le_trans hC
  apply le_trans (MvPolynomial.degreeOf_mul_le c _ _)
  rw [degree_pow_exact c _ (Delta_ne _),Delta_coordinate_degree]
  have hQ : MvPolynomial.degreeOf c Q≤3*(k+3)-3 := native_residual_degree k (q+1) (by omega) c
  have hp' : p=p-1+1:=by omega
  have he : p*(2*(k+3)-1)=(p-1)*(2*(k+3)-1)+(2*(k+3)-1):=by nth_rewrite 1 [hp']; ring
  have hN : 2*(k+2)+1=2*(k+3)-1:=by omega
  rw [show (p-1)*(2*(k+2)+1)=(p-1)*(2*(k+3)-1) by rw [hN],he]
  omega

end FQHEResearch.JainA02TargetFlux
