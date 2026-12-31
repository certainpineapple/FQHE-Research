import FQHEResearch.JainJK02MatchingRegular
import FQHEResearch.JainPhysicalTensorProjection
import FQHEResearch.JainJK02NativeScale

open scoped BigOperators
namespace FQHEResearch.JainJK01Samples
open MvPolynomial
open JainA02ActualCurve JainA03PhysicalCusp JainJK02Curve JainJK02NativeScale
open JainPhysicalTensorProjection JainUnshiftedProjected JainProjectedCoefficient
open JainElectronicGlobalChain JainVandermondeExpansion JainActualPartial JainOrderedParticle JainCuspNormal

/-- Literal physical tensor-product full projection polynomial.
Each native numerator row carries precisely one physical M+2
sphere normalization; the actual one-particle integration theorem
and actual_tensor_coefficient justify all 2n factors. -/
noncomputable def nativePhysicalProjection (n q : ℕ) : JainA02ActualCurve.CPoly n :=
  (((manuscriptC n q:ℝ):ℂ)^(2*n))⁻¹ •
    MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial n q (physicalM n q))

theorem native_physical_coeff (n q : ℕ) (hn : 2≤n) (hq : 0<q)
    (m : Fin n × Bool → Fin (physicalFlux n q+1)) :
    MvPolynomial.coeff (exponentVector (fun i=>(m i).val)) (nativePhysicalProjection n q)=
      tensorCoeff n q m := by
  have hC : 0<manuscriptC n q := by
    unfold manuscriptC
    have hq' : 0<(q:ℝ) := by exact_mod_cast hq
    have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
    exact add_pos (mul_pos hq' (by linarith)) (by linarith)
  have H := actual_tensor_coefficient n q hn m
  rw [flux_cast n q hn,← manuscriptC_eq] at H
  unfold nativePhysicalProjection
  rw [coeff_smul,coeff_map]
  change (((manuscriptC n q:ℝ):ℂ)^(2*n))⁻¹ *
    (↑(MvPolynomial.coeff (exponentVector fun i=>(m i).val)
      (unshiftedProjectedPolynomial n q (physicalM n q))):ℂ)=_
  rw [← H]
  change (((manuscriptC n q:ℝ):ℂ)^(2*n))⁻¹ *
    ((((manuscriptC n q:ℝ):ℂ)^(2*n))*tensorCoeff n q m)=_
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hC.ne')),one_mul]

/-- Cross-multiplied exact manuscript normalization at every q+1>0:
it is the same polynomial identity for q>p (exact division) or q≤p.
No negative exponents or division in a polynomial ring are assumed. -/
theorem native_sample_cross (k p q : ℕ) (hp : 0<p) :
    MvPolynomial.map Complex.ofRealHom (orderedVandermonde (k+3))^q *
      (curveState k p hp (physicalParameter q)).val =
      (((manuscriptC (k+3) (q+1)/((q+1:ℕ):ℝ))^(k+4):ℝ):ℂ) •
        (MvPolynomial.map Complex.ofRealHom (orderedVandermonde (k+3))^(p-1) *
          nativePhysicalProjection (k+3) (q+1)) := by
  rw [curveState_sample]
  change _ * ((normScale k p q:ℂ) •
    MvPolynomial.map Complex.ofRealHom ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)))=_
  rw [normScale_manuscript k p q hp]
  unfold nativePhysicalProjection
  rw [nativeResidual_spec k (q+1)]
  simp only [map_mul,map_pow,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_div,C_mul',mul_smul_comm,smul_mul_assoc,smul_smul]
  let C : ℂ := (manuscriptC (k+3) (q+1):ℝ)
  let Q : ℂ := ((q+1:ℕ):ℝ)
  have hC : C≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold manuscriptC
    have hm : 0<2*((k+3:ℕ):ℝ)-1 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact (add_pos (mul_pos (by positivity) hm) (by positivity)).ne'
  have hQ : Q≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    dsimp [Q]
    positivity
  have hscale : (C^(k+2)*Q^(k+4))⁻¹ =
      (C/Q)^(k+4)*(C^(2*(k+3)))⁻¹ := by
    have hpow : C^(2*(k+3))=C^(k+2)*C^(k+4) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow,div_pow]
    field_simp
    ring
  let D := MvPolynomial.map Complex.ofRealHom (orderedVandermonde (k+3))
  let R := MvPolynomial.map Complex.ofRealHom (nativeResidual k (q+1))
  change (C^(k+2)*Q^(k+4))⁻¹ • (D^q * (D^(p-1)*R)) =
    ((C/Q)^(k+4)*(C^(2*(k+3)))⁻¹) • (D^(p-1)*(D^(q+1-1)*R))
  rw [hscale,show q+1-1=q by omega]
  congr 1
  ring

end FQHEResearch.JainJK01Samples
