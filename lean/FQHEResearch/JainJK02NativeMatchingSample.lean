import FQHEResearch.JainJK02MatchingDeterminant
import FQHEResearch.JainJK02NativeScale
import FQHEResearch.JainJK02Curve
import FQHEResearch.JainA02TargetClusterOrder

open scoped BigOperators
namespace FQHEResearch.JainJK02NativeMatchingSample
open MvPolynomial
open JainJK02MatchingDeterminant JainJK02DeterminantRead JainJK02LiteralColumns
open JainJK02VandermondeRead JainJK02NativeScale JainJK02Curve JainJK02RebasedRows
open JainA02ActualCurve JainA02OriginalEq4 JainA03PhysicalCusp JainCuspNormal
open JainA02TargetClusterOrder JainA02ActualSingletLink JainA02ActualSingletRows
open JainA02OperatorDeterminant JainA02PhysicalDelta JainA02RelativeIdeal JainActualPartial
open JainActualDifferentialProjection JainVandermondeExpansion JainOrderedParticle
open JainElectronicGlobalChain JainUnshiftedProjected

noncomputable def residualC (k q : ℕ) : P (2*(k+2)+1) :=
  particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q))

theorem fluxM_native_eq (k q : ℕ) :
    fluxM (k+2) q=((physicalM (k+3) q:ℝ):ℂ) := by
  unfold fluxM physicalM
  push_cast
  ring

/-- Exact normalized full determinant at native q+1, on the
actual physical Delta, equals the actual normalized residual
times Delta^q. The target exponent p does not enter the raw
projection and appears only in the scalar normalization. -/
theorem native_scaled_det (k p q : ℕ) (hp : 0<p) :
    operatorDet (normalizedOperator (t:=k+2) (q+1)) (fullList (k+3))
      ((Delta (2*(k+2)+1))^(q+1)) =
      (normScale k p q:ℂ) • ((Delta (2*(k+2)+1))^q*residualC k (q+1)) := by
  have hDelta : particleComplexEquiv (k+2) (orderedVanderR (R:=ℂ) (k+3))=
      Delta (2*(k+2)+1) := by
    have he : MvPolynomial.map Complex.ofRealHom (orderedVandermonde (k+3))=
        orderedVanderR (R:=ℂ) (k+3) := by
      unfold orderedVandermonde orderedVanderR
      simp only [map_prod,map_sub,MvPolynomial.map_X]
    rw [← he,actual_Delta_transport]
  have hraw : operatorDet (physicalRow (fluxM (k+2) (q+1))) (fullList (k+3))
      ((Delta (2*(k+2)+1))^(q+1)) =
      (Delta (2*(k+2)+1))^q * residualC k (q+1) := by
    conv_lhs => rw [fluxM_native_eq,← hDelta,← actual_unshifted_operatorDet]
    rw [native_residual_transport,Nat.add_sub_cancel] <;> rfl
  unfold normalizedOperator
  rw [rebased_det,hraw]
  have hC : fluxM (k+2) (q+1)+2=((manuscriptC (k+3) (q+1):ℝ):ℂ) := by
    rw [fluxM_native_eq,manuscriptC_eq]
    push_cast
    ring
  have hs : ((fluxM (k+2) (q+1)+2)⁻¹)^(k+2)*
      (((q+1:ℕ):ℂ)⁻¹)^(k+2+2)=(normScale k p q:ℂ) := by
    rw [hC,normScale_manuscript k p q hp]
    push_cast
    simp [mul_inv_rev,inv_pow,mul_comm]
  rw [hs]

/-- Every distinct-point native sample of the actual normalized
curve equals the original matching formula at λ=1/(q+1).
This cancellation keeps target Jastrow exponent p intact, even
when q+1>p; no negative polynomial powers occur. -/
theorem curve_sample_matching (k p q : ℕ) (hp : 0<p)
    (z : Fin (2*(k+2)+2)→ℂ) (hz : Function.Injective z) :
    MvPolynomial.eval z (particleComplexEquiv (k+2)
      (curveState k p hp (physicalParameter q)).val) =
      (MvPolynomial.eval z (Delta (2*(k+2)+1)))^p*
        matchingSum (((q+1:ℕ):ℂ)⁻¹) z := by
  let d := MvPolynomial.eval z (Delta (2*(k+2)+1))
  let S := matchingSum (((q+1:ℕ):ℂ)⁻¹) z
  let r := MvPolynomial.eval z (residualC k (q+1))
  have hd : d≠0 := by
    dsimp [d]
    rw [deltaValue_product]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have hn : e.val.1≠e.val.2 := fun h=>(ne_of_lt e.prop) (congrArg Fin.val h)
    exact sub_ne_zero.mpr (hz.ne hn.symm)
  have he := normalizedDet_matching z hz (q+1) (by omega)
  rw [native_scaled_det k p q hp,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_mul,map_pow,eval_C] at he
  change (normScale k p q:ℂ)*(d^q*r)=d^(q+1)*S at he
  have hc : (normScale k p q:ℂ)*r=d*S := by
    apply mul_left_cancel₀ (pow_ne_zero q hd)
    calc
      _=(normScale k p q:ℂ)*(d^q*r):=by ring
      _=d^(q+1)*S:=he
      _=_:=by rw [pow_succ]; ring
  rw [curveState_sample]
  change MvPolynomial.eval z (particleComplexEquiv (k+2)
    ((normScale k p q:ℂ)•MvPolynomial.map Complex.ofRealHom
      ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1))))=_
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  have hC : particleComplexEquiv (k+2) (MvPolynomial.C (normScale k p q:ℂ)) =
      MvPolynomial.C (normScale k p q:ℂ) := (particleComplexEquiv (k+2)).commutes _
  simp only [map_mul,map_pow,hC,actual_Delta_transport,eval_C]
  change (normScale k p q:ℂ)*(d^(p-1)*r)=d^p*S
  calc
    _=d^(p-1)*((normScale k p q:ℂ)*r):=by ring
    _=d^(p-1)*(d*S):=by rw [hc]
    _=_:=by rw [← mul_assoc,← pow_succ,show p-1+1=p by omega]

end FQHEResearch.JainJK02NativeMatchingSample
