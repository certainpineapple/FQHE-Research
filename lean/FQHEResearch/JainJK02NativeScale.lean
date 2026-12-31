import FQHEResearch.JainA02ActualCurve
import FQHEResearch.JainAnyTargetActual
import FQHEResearch.JainA03PhysicalCusp

namespace FQHEResearch.JainJK02NativeScale
open JainA02ActualCurve JainAnyTargetActual JainA03PhysicalCusp
open JainElectronicChoiceChain JainElectronicGlobalChain
open JainLocalTransfer JainCalibrationActual

/-- The manuscript factor C_q=q(2n-1)+n equals the raw projection
denominator physicalM+2. -/
noncomputable def manuscriptC (n q : ℕ) : ℝ :=
  (q:ℝ)*(2*(n:ℝ)-1)+(n:ℝ)

theorem manuscriptC_eq (n q : ℕ) :
    manuscriptC n q=physicalM n q+2 := by
  unfold manuscriptC physicalM
  ring

/-- Raw projected numerator to the normalized matching-family
sample: C_q^(n-1) q^(n+1), n=k+3. This is not an assumed
matching identity; it is exactly the scale of the accepted root. -/
theorem numeratorScale (k q : ℕ) : commonFactor (k+1) q*(q:ℝ)^2 =
    manuscriptC (k+3) q^(k+2)*(q:ℝ)^(k+4) := by
  unfold commonFactor
  rw [manuscriptC_eq]
  have h : k+1+2=k+3 := by omega
  rw [h]
  rw [show (k+1)+1=k+2 by omega]
  rw [show k+4=k+2+2 by omega,pow_add]
  ring

theorem normScale_manuscript (k p q : ℕ) (hp : 0<p) :
    normScale k p q =
      (manuscriptC (k+3) (q+1)^(k+2)*((q+1:ℕ):ℝ)^(k+4))⁻¹ := by
  unfold normScale commonP rootCoeff
  rw [actual_any_target_root k p (q+1) hp (by omega) _ (nativeResidual_spec k (q+1))]
  rw [numeratorScale]
  have hq : 0<((q+1:ℕ):ℝ) := by positivity
  have hC : 0<manuscriptC (k+3) (q+1) := by
    unfold manuscriptC
    have hm : 0<2*((k+3:ℕ):ℝ)-1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact add_pos (mul_pos hq hm) (by positivity)
  have hpar : parameter (((q+1:ℕ):ℝ))≠0 := by unfold parameter; positivity
  have hden : manuscriptC (k+3) (q+1)^(k+2)*((q+1:ℕ):ℝ)^(k+4)≠0 :=
    mul_ne_zero (pow_ne_zero _ hC.ne') (pow_ne_zero _ hq.ne')
  let A := manuscriptC (k+3) (q+1)^(k+2)*((q+1:ℕ):ℝ)^(k+4)
  let B := parameter (((q+1:ℕ):ℝ))^2
  change B/(A*B)=A⁻¹
  have hA : A≠0 := hden
  have hB : B≠0 := pow_ne_zero _ hpar
  apply (div_eq_iff (mul_ne_zero hA hB)).2
  rw [← mul_assoc,inv_mul_cancel₀ hA,one_mul]

end FQHEResearch.JainJK02NativeScale
