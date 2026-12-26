import FQHEResearch.JainA04ActualTarget

open scoped BigOperators
namespace FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainA04ActualTarget
open FQHEResearch.JainActualResidualSupport
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainActualVandermondeDivisibility
open FQHEResearch.JainResidualActualExtraction
open FQHEResearch.JainResidualCoordinates
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainTargetTransferModel
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer

/-- Original Eq7 ordinary exponent at arbitrary positive p. -/
def physicalExponentP {k : ℕ} (p : ℕ) (s : Fin (k+2)→Bool)
    (c : Fin (k+2)×Bool) : ℕ :=
  requestedExponent p (physicalWord s) c-1

theorem requested_positiveP {k : ℕ} (p : ℕ) (hp : 0<p)
    (s : Fin (k+2)→Bool) (c : Fin (k+2)×Bool) :
    0<requestedExponent p (physicalWord s) c := by
  rcases c with ⟨i,b⟩
  by_cases h0 : i.val=0
  · have ha : active k i=false := by simp [active,h0]
    cases b <;> simp [requestedExponent,physicalWord,ha,h0,hp]
  · have hi : 0 < i.val := Nat.pos_of_ne_zero h0
    cases b <;> cases hs : physicalWord s i <;>
      simp only [requestedExponent,Prod.fst,Prod.snd,hs,Bool.false_eq_true,if_false,if_true,if_pos rfl] <;> omega

theorem ordinary_coeff_targetP {k p : ℕ} (hp : 0<p)
    (P : Poly (k+2)) (s : Fin (k+2)→Bool) :
    MvPolynomial.coeff (exponentVector (physicalExponentP p s)) P =
      MvPolynomial.coeff (exponentVector (requestedExponent p (physicalWord s)))
        (particleMonomial (k+2)*P) := by
  unfold particleMonomial
  have he : exponentVector (requestedExponent p (physicalWord s))=
      exponentVector (fun _ : Fin (k+2)×Bool=>1)+exponentVector (physicalExponentP p s) := by
    ext c
    change requestedExponent p (physicalWord s) c=1+(requestedExponent p (physicalWord s) c-1)
    have h := requested_positiveP p hp s c
    omega
  rw [he,MvPolynomial.coeff_monomial_mul]
  simp

/-- The R/S coefficient at any common flux p ≥ 1 follows by transporting
the quotient after extracting the Vandermonde power. -/
theorem actual_mixed_of_quotient (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (s : Fin (k+3)→Bool) (hs : validWord (active (k+1)) s) :
    MvPolynomial.coeff (exponentVector (physicalExponentP p s))
      ((orderedVandermonde (k+3))^(p-1)*Q0)=
      commonFactor (k+1) q*
        mixedModel q (active (k+1)) (chainKernel (k+1) q) (fun _=>p-1) s := by
  let Q := particleMonomial (k+3)*Q0
  have hdiv : shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q := by
    rw [shifted_eq_particleMonomial_mul,hQ0]
    unfold Q
    ring
  have hQ : Q≠0 := by
    intro hz
    exact native_polynomial_ne_zero k q hq (by rw [hdiv,hz,mul_zero])
  have hmin := actual_residual_even_min (k+3) q hq Q hQ hdiv
  have hodd (j : ℕ) (hj : j≤2*(k+3)) :=
    actual_residual_ordered_min (k+3) q hq Q hQ hdiv j hj
  have hmax (c : Fin (k+3)×Bool) :=
    actual_residual_coordinate_max (k+3) q (by omega) hq Q hQ hdiv c
  have hA (i : Fin (k+3)) : FQHEResearch.JainPairActualRemultiply.earlyPowerBound
      (residualLeading (k+1) Q) (i,false) (baseA (k+1) i) :=
    residual_early_from_extrema (k+1) Q0 hodd hmax i
  have hB (i : Fin (k+3)) (_ : active (k+1) i=true) : 1≤baseB (k+1) i :=
    baseB_pos (k+1) i
  have hbase (w : Fin (k+3)→Bool) (hw : validWord (active (k+1)) w) :
      mixedCoeff (residualLeading (k+1) Q) (baseA (k+1)) (baseB (k+1)) (fun _=>q-1) w=
      MvPolynomial.coeff (exponentVector (requestedExponent q (physicalWord w)))
        (shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)) :=
    residual_native_base (k+1) q hq Q hmin hdiv w hw
  rw [ordinary_coeff_targetP hp]
  have he : particleMonomial (k+3)*((orderedVandermonde (k+3))^(p-1)*Q0)=
      (orderedVandermonde (k+3))^(p-1)*Q := by
    unfold Q
    ring
  rw [he,actual_remultiplied_coefficient (k+1) p hp Q hmin s hs,
    mixed_actual_transport (k+1) q hq _ _ _ hA hB hbase _ s hs]

/-- Actual all-R mixed chain does not depend on the target p
or on any local offset, since all R local corrections vanish. -/
theorem allR_offset_independent (k q : ℕ) (off off' : Fin (k+2)→ℕ) :
    mixedModel q (active k) (chainKernel k q) off (fun _=>false)=
      mixedModel q (active k) (chainKernel k q) off' (fun _=>false) := by
  have he : mixedWeight q (active k) off (fun _=>false)=
      mixedWeight q (active k) off' (fun _=>false) := by
    funext i a
    cases h : active k i <;> simp [mixedWeight,h]
  unfold mixedModel
  rw [he]

/-- Root coefficient for arbitrary target p equals the already
accepted p=2 root of exactly the same physical quotient and is
nonzero. This identifies monic normalization across all p. -/
theorem actual_any_target_root (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0) :
    MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ : Fin (k+3)=>false)))
      ((orderedVandermonde (k+3))^(p-1)*Q0) =
      commonFactor (k+1) q*(q:ℝ)^2*(parameter (q:ℝ))^2 := by
  let r : Fin (k+3)→Bool := fun _=>false
  have hr : validWord (active (k+1)) r := by intro i _; rfl
  rw [actual_mixed_of_quotient k p q hp hq Q0 hQ0 r hr]
  rw [show mixedModel q (active (k+1)) (chainKernel (k+1) q) (fun _=>p-1) r=
    mixedModel q (active (k+1)) (chainKernel (k+1) q) (fun _=>1) r
    from allR_offset_independent (k+1) q _ _]
  rw [targetModel_eq (k+1) q hq r,target_full_chain_rows (k+1) q hq]
  have hri : internalWord r=(fun _=>false) := rfl
  rw [hri,targetRows_allR_nonempty]
  unfold leftRow
  simp only [Prod.fst,Prod.snd,zero_mul,add_zero]
  ring

theorem actual_any_target_root_ne (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0) :
    MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ : Fin (k+3)=>false)))
      ((orderedVandermonde (k+3))^(p-1)*Q0) ≠ 0 := by
  rw [actual_any_target_root k p q hp hq Q0 hQ0]
  have hc := native_common_ne (k+1) q hq
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hX : parameter (q:ℝ)≠0 := by unfold parameter; positivity
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hqR)) (pow_ne_zero _ hX)

end FQHEResearch.JainAnyTargetActual
