import FQHEResearch.JainJK02NativeMatchingSample
import FQHEResearch.JainFourCommonFlux

namespace FQHEResearch.JainJK02FourSample
open MvPolynomial
open JainJK02MatchingDeterminant JainJK02DeterminantRead JainJK02LiteralColumns
open JainJK02NativeMatchingSample JainJK02RebasedRows JainJK02VandermondeRead
open JainA02ActualSingletLink JainA02ActualSingletRows JainA02RelativeIdeal
open JainA02OperatorDeterminant JainActualDifferentialProjection JainActualPartial
open JainA02PhysicalDelta JainA02Eq14Factors JainOrderedParticle JainVandermondeExpansion
open JainA02FourBoundary JainA02FourCompletion JainFourCommonFlux JainA02TargetClusterOrder
open JainElectronicGlobalChain JainUnshiftedProjected

theorem four_det_raw (q : ℕ) :
    operatorDet (physicalRow (fluxM 1 q)) (fullList 2) ((Delta 3)^q)=nativeFour q := by
  have hD : particleComplexEquiv 1 (orderedVanderR (R:=ℂ) 2)=Delta 3 := by
    have he : MvPolynomial.map Complex.ofRealHom (orderedVandermonde 2)=
        orderedVanderR (R:=ℂ) 2 := by
      unfold orderedVandermonde orderedVanderR
      simp only [map_prod,map_sub,MvPolynomial.map_X]
    rw [← he,actual_Delta_transport]
  have hM : fluxM 1 q=((physicalM 2 q:ℝ):ℂ) := by
    unfold fluxM physicalM
    push_cast
    ring
  rw [hM,← hD,← actual_unshifted_operatorDet]
  rfl

noncomputable def fourScale (q : ℕ) : ℂ :=
  (fluxM 1 q+2)⁻¹*((q:ℂ)⁻¹)^3

theorem fourScale_ne (q : ℕ) (hq : 0<q) : fourScale q≠0 := by
  unfold fourScale
  exact mul_ne_zero (inv_ne_zero (fluxM_add_two_ne 1 q hq))
    (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (Nat.ne_of_gt hq))))

theorem four_det_scaled (q : ℕ) :
    operatorDet (normalizedOperator (t:=1) q) (fullList 2) ((Delta 3)^q)=
      fourScale q • nativeFour q := by
  unfold normalizedOperator
  rw [rebased_det,four_det_raw]
  simp [fourScale]

/-- For every positive native sample and every target p the literal
matching expression gives one common nonzero physical four-body
ray.  The scalar is independent of the coordinate tuple. -/
theorem four_matching_sample (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    ∃ c : ℂ,c≠0 ∧ ∀ z : Fin 4→ℂ,Function.Injective z→
      (MvPolynomial.eval z (Delta 3))^p*matchingSum (t:=1) ((q:ℂ)⁻¹) z=
        c*MvPolynomial.eval z (nativeFour p) := by
  obtain ⟨Q,hQ⟩:=four_quotient_exists q
  obtain ⟨hF,hnF⟩:=four_common_flux p q hp hq Q hQ
  rw [← (four_eq_line p hp).1] at hF
  obtain ⟨b,hb⟩:=hF
  change b•nativeFour p=Delta 3^(p-1)*Q at hb
  have hbn : b≠0:=by intro h; exact hnF (by rw [← hb,h,zero_smul])
  refine ⟨fourScale q*b,mul_ne_zero (fourScale_ne q hq) hbn,?_⟩
  intro z hz
  let d:=MvPolynomial.eval z (Delta 3)
  have hd : d≠0 := by
    dsimp [d]
    rw [deltaValue_product]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have hne : e.val.1≠e.val.2 := fun h=>(ne_of_lt e.prop) (congrArg Fin.val h)
    exact sub_ne_zero.mpr (hz.ne hne.symm)
  have he:=normalizedDet_matching (t:=1) z hz q hq
  rw [four_det_scaled,hQ,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_mul,map_pow,eval_C] at he
  change fourScale q*(d^(q-1)*MvPolynomial.eval z Q)=d^q*matchingSum _ _ at he
  have hc : fourScale q*MvPolynomial.eval z Q=d*matchingSum (t:=1) ((q:ℂ)⁻¹) z := by
    apply mul_left_cancel₀ (pow_ne_zero (q-1) hd)
    calc
      _=fourScale q*(d^(q-1)*MvPolynomial.eval z Q):=by ring
      _=d^q*matchingSum _ _:=he
      _=_:=by rw [← mul_assoc,← pow_succ,show q-1+1=q by omega]
  have hbz:=congrArg (MvPolynomial.eval z) hb
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_mul,map_pow,eval_C] at hbz
  change b*MvPolynomial.eval z (nativeFour p)=d^(p-1)*MvPolynomial.eval z Q at hbz
  change d^p*matchingSum _ _=_
  calc
    _=d^(p-1)*(d*matchingSum _ _):=by rw [← mul_assoc,← pow_succ,show p-1+1=p by omega]
    _=d^(p-1)*(fourScale q*MvPolynomial.eval z Q):=by rw [hc]
    _=fourScale q*(d^(p-1)*MvPolynomial.eval z Q):=by ring
    _=_:=by rw [← hbz]; ring

end FQHEResearch.JainJK02FourSample
