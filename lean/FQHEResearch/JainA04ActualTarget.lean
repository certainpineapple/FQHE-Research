import FQHEResearch.JainActualResidualSupport
import FQHEResearch.JainTargetTransportActual
import FQHEResearch.JainElectronicNativeNormalization

open scoped BigOperators
namespace FQHEResearch.JainA04ActualTarget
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

def physicalExponent {k : ℕ} (s : Fin (k+2) → Bool) (c : Fin (k+2) × Bool) : ℕ :=
  requestedExponent 2 (physicalWord s) c-1

theorem requested_positive {k : ℕ} (s : Fin (k+2) → Bool) (c : Fin (k+2) × Bool) :
    0<requestedExponent 2 (physicalWord s) c := by
  rcases c with ⟨i,b⟩
  by_cases h0 : i.val=0
  · have ha : active k i=false := by simp [active,h0]
    cases b <;> simp [requestedExponent,physicalWord,ha,h0]
  · have hi : 0 < i.val := Nat.pos_of_ne_zero h0
    cases b <;> cases hs : physicalWord s i <;> simp only [requestedExponent,Prod.fst,Prod.snd,hs,Bool.false_eq_true,if_false,if_true,if_pos rfl] <;> omega

/-- Actual ordinary labeled physical coefficient, removing exactly
one variable per particle from the shifted polynomial. -/
theorem ordinary_coeff_target {k : ℕ} (P : Poly (k+2)) (s : Fin (k+2) → Bool) :
    MvPolynomial.coeff (exponentVector (physicalExponent s)) P=
      MvPolynomial.coeff (exponentVector (requestedExponent 2 (physicalWord s)))
        (particleMonomial (k+2)*P) := by
  unfold particleMonomial
  have he : exponentVector (requestedExponent 2 (physicalWord s))=
      exponentVector (fun _ : Fin (k+2)×Bool =>1)+
        exponentVector (physicalExponent s) := by
    ext c
    change requestedExponent 2 (physicalWord s) c=
      1+(requestedExponent 2 (physicalWord s) c-1)
    have h := requested_positive s c
    omega
  rw [he,MvPolynomial.coeff_monomial_mul]
  simp

theorem targetRowStep_scale (x c : ℝ) (s : Bool) (z : ℝ×ℝ) :
    rsRowStep x s (scaleRow c z)=scaleRow c (rsRowStep x s z) := by
  cases s <;> apply Prod.ext <;> simp [rsRowStep,scaleRow] <;> ring

theorem targetRows_scale (x c : ℝ) (n : ℕ) (s : Fin n→Bool) (z : ℝ×ℝ) :
    targetRowProduct x n s (scaleRow c z)=scaleRow c (targetRowProduct x n s z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [targetRowProduct,targetRowStep_scale,ih,targetRowProduct]

theorem targetRows_allR_fixed (x z : ℝ) (n : ℕ) :
    targetRowProduct x n (fun _=>false) (z,0)=(z,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [targetRowProduct,rsRowStep] using ih

theorem targetRows_allR_nonempty (x : ℝ) (k : ℕ) (z : ℝ×ℝ) :
    targetRowProduct x (k+1) (fun _=>false) z=(z.1,0) := by
  simpa [targetRowProduct,rsRowStep] using targetRows_allR_fixed x z.1 k

/-- Actual target raw coefficient for any q and every internal
word, once ordinary common quotient Q is chosen by the actual
divisibility theorem. All physical lower bounds and the native
coefficient identification are derived, not assumptions. -/
theorem exists_actual_target_rows (k q : ℕ) (hq : 0<q) :
    ∃ Q0 : Poly (k+3),
      unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
        (orderedVandermonde (k+3))^(q-1)*Q0 ∧
      ∀ s : Fin (k+3)→Bool,validWord (active (k+1)) s →
      MvPolynomial.coeff (exponentVector (physicalExponent s))
        (orderedVandermonde (k+3)*Q0)=
          commonFactor (k+1) q*(q : ℝ)^2*
            ((targetRowProduct (parameter (q : ℝ)) (k+1) (internalWord s) (unitLeft q)).1*
              parameter (q : ℝ)+
             (targetRowProduct (parameter (q : ℝ)) (k+1) (internalWord s) (unitLeft q)).2*
              (parameter (q : ℝ)-2)) := by
  obtain ⟨Q0,hQ0⟩ := actual_unshifted_vandermonde_dvd (k+2) q (physicalM (k+3) q)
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
  have hbase (s : Fin (k+3)→Bool) (hs : validWord (active (k+1)) s) :
      mixedCoeff (residualLeading (k+1) Q) (baseA (k+1)) (baseB (k+1)) (fun _=>q-1) s=
      MvPolynomial.coeff (exponentVector (requestedExponent q (physicalWord s)))
        (shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)) :=
    residual_native_base (k+1) q hq Q hmin hdiv s hs
  refine ⟨Q0,hQ0,?_⟩
  intro s hs
  rw [ordinary_coeff_target]
  have he : particleMonomial (k+3)*(orderedVandermonde (k+3)*Q0)=
      (orderedVandermonde (k+3))^(2-1)*Q := by
    unfold Q
    norm_num
    ring
  rw [he,actual_remultiplied_coefficient (k+1) 2 (by omega) Q hmin s hs,
    transported_target_rows (k+1) q hq _ _ _ hA hB hbase s hs]
  have hleft : leftRow q=scaleRow (-(q : ℝ)) (unitLeft q) := rfl
  rw [hleft,targetRows_scale]
  unfold scaleRow
  ring

/-- Literal original A04 arbitrary q, p=2 normalized coefficient
theorem for the physical common quotient polynomial. Denominator
is the actual all-R electronic coefficient and is nonzero.
This concludes the matrix formula, not a model identity.
Intrinsic physical full-shell identification is a separate
analytic dependency proved by the sphere/row modules. -/
theorem actual_A04_normalized (k q : ℕ) (hq : 0<q) :
    ∃ Q0 : Poly (k+3),
      unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
        (orderedVandermonde (k+3))^(q-1)*Q0 ∧
      ∀ s r : Fin (k+3)→Bool,
      validWord (active (k+1)) s→validWord (active (k+1)) r→
      internalWord r=(fun _=>false) →
      MvPolynomial.coeff (exponentVector (physicalExponent r))
        (orderedVandermonde (k+3)*Q0)≠0 ∧
      MvPolynomial.coeff (exponentVector (physicalExponent s))
        (orderedVandermonde (k+3)*Q0) /
      MvPolynomial.coeff (exponentVector (physicalExponent r))
        (orderedVandermonde (k+3)*Q0)=
        (((targetRowProduct (parameter (q : ℝ)) (k+1) (internalWord s) (unitLeft q)).1*
           parameter (q : ℝ)+
          (targetRowProduct (parameter (q : ℝ)) (k+1) (internalWord s) (unitLeft q)).2*
           (parameter (q : ℝ)-2))/(parameter (q : ℝ))^2) := by
  obtain ⟨Q0,hQ0,hrows⟩ := exists_actual_target_rows k q hq
  refine ⟨Q0,hQ0,?_⟩
  intro s r hs hr hri
  have hroot := hrows r hr
  rw [hri,targetRows_allR_nonempty] at hroot
  have he :
      MvPolynomial.coeff (exponentVector (physicalExponent r))
        (orderedVandermonde (k+3)*Q0)=
      commonFactor (k+1) q*(q : ℝ)^2*(parameter (q : ℝ))^2 := by
    rw [hroot]
    unfold unitLeft
    simp only [Prod.fst,Prod.snd,zero_mul,add_zero] <;> ring
  have hc := native_common_ne (k+1) q hq
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have hX : parameter (q : ℝ)≠0 := by unfold parameter; positivity
  constructor
  · rw [he]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hqR)) (pow_ne_zero _ hX)
  · rw [hrows s hs,he]
    field_simp [hc,hqR,hX]
    <;> ring

end FQHEResearch.JainA04ActualTarget
