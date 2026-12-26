import FQHEResearch.JainElectronicNativeRows
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainLocalTransfer

noncomputable def scaleRow (c : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (c*z.1,c*z.2)
noncomputable def unitLeft (q : ℕ) : ℝ×ℝ := (parameter (q : ℝ),2-parameter (q : ℝ))

theorem nativeRowStep_scale (q : ℕ) (s : Bool) (c : ℝ) (z : ℝ×ℝ) :
    nativeRowStep q s (scaleRow c z)=scaleRow c (nativeRowStep q s z) := by
  cases s <;> apply Prod.ext <;> simp [nativeRowStep,scaleRow] <;> ring

theorem nativeRowProduct_scale (q n : ℕ) (s : Fin n → Bool) (c : ℝ) (z : ℝ×ℝ) :
    nativeRowProduct q n s (scaleRow c z)=scaleRow c (nativeRowProduct q n s z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [nativeRowProduct,nativeRowStep_scale,ih,nativeRowProduct]

theorem allR_fixed (q n : ℕ) (t : ℝ) :
    nativeRowProduct q n (fun _ => false) (t,0)=(t,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [nativeRowProduct,nativeRowStep] using ih

theorem allR_nonempty (q k : ℕ) (z : ℝ×ℝ) :
    nativeRowProduct q (k+1) (fun _ => false) z=(z.1,0) := by
  simpa [nativeRowProduct,nativeRowStep] using allR_fixed q k z.1

/-- Actual projected root coefficient is nonzero and exactly the
common row/difference factor times q²X². This is the denominator
that must be used in the monic physical normalization. -/
theorem actual_root_native (k q : ℕ) (hq : 0<q)
    (s : Fin (k+3) → Bool) (hL : s 0=true)
    (hR : s (Fin.last (k+2))=true) (hI : internalWord s=fun _ => false) :
    MvPolynomial.coeff (exponentVector (requestedExponent q s))
      (shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)) =
      commonFactor (k+1) q*(q : ℝ)^2*(parameter (q : ℝ))^2 := by
  rw [actual_coefficient_native_rows (k+1) q hq s hL hR,hI,allR_nonempty]
  unfold leftRow
  simp <;> ring

theorem native_common_ne (k q : ℕ) (hq : 0<q) : commonFactor k q≠0 := by
  have hqR : 0<(q : ℝ) := by exact_mod_cast hq
  have hkR : 0≤(k : ℝ) := by positivity
  have hM : 0<physicalM (k+2) q+2 := by
    unfold physicalM
    simp only [Nat.cast_add,Nat.cast_ofNat]
    nlinarith
  unfold commonFactor
  positivity

/-- The exact normalized q-native physical coefficient; when q=2
this is the paper's target transfer, not a hypothetical chain
ratio. For q≠2 one still must remultiply the common Vandermonde. -/
theorem actual_native_root_ratio (k q : ℕ) (hq : 0<q)
    (s r : Fin (k+3) → Bool)
    (hL : s 0=true) (hR : s (Fin.last (k+2))=true)
    (hrL : r 0=true) (hrR : r (Fin.last (k+2))=true)
    (hrI : internalWord r=fun _ => false) :
    MvPolynomial.coeff (exponentVector (requestedExponent q s))
      (shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)) /
      MvPolynomial.coeff (exponentVector (requestedExponent q r))
        (shiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)) =
      (((nativeRowProduct q (k+1) (internalWord s) (unitLeft q)).1*parameter (q : ℝ)+
       (nativeRowProduct q (k+1) (internalWord s) (unitLeft q)).2*(parameter (q : ℝ)-2)) /
        (parameter (q : ℝ))^2) := by
  rw [actual_coefficient_native_rows (k+1) q hq s hL hR,
    actual_root_native k q hq r hrL hrR hrI]
  have he : leftRow q=scaleRow (-(q : ℝ)) (unitLeft q) := rfl
  rw [he,nativeRowProduct_scale]
  unfold scaleRow
  have hc := native_common_ne (k+1) q hq
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  have hX : parameter (q : ℝ)≠0 := by unfold parameter; positivity
  field_simp [hc,hqR,hX]
  <;> ring

end FQHEResearch.JainElectronicNativeNormalization
