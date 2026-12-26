import FQHEResearch.JainRDNativeRows
import FQHEResearch.JainAnyTargetActual

namespace FQHEResearch.JainRDNormalized
open FQHEResearch.JainRDNativeRows
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainElectronicNativeNormalization
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainLocalTransfer

theorem rdRowStep_scale (x c : ℝ) (w : Bool) (z : ℝ×ℝ) :
    rdRowStep x w (scaleRow c z)=scaleRow c (rdRowStep x w z) := by
  cases w <;> apply Prod.ext <;> simp [rdRowStep,scaleRow] <;> ring

theorem rdRows_scale (x c : ℝ) (n : ℕ) (w : Fin n→Bool) (z : ℝ×ℝ) :
    rdRowProduct x n w (scaleRow c z)=scaleRow c (rdRowProduct x n w z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [rdRowProduct,rdRowStep_scale,ih,rdRowProduct]

/-- Original normalized actual R/D coefficient for all p,q≥1.
The denominator is the actual all-R ordinary root coefficient,
not a formal normalization or a Fock coefficient. -/
theorem actual_RD_normalized (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (w : Fin (k+3)→Bool) :
    actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q0) w /
      MvPolynomial.coeff (exponentVector (physicalExponentP p (fun _ : Fin (k+3)=>false)))
        ((orderedVandermonde (k+3))^(p-1)*Q0)=
      ((rdRowProduct (parameter (q:ℝ)) (k+1) (internalWord w) (unitLeft q)).1*
         parameter (q:ℝ)+
       (rdRowProduct (parameter (q:ℝ)) (k+1) (internalWord w) (unitLeft q)).2*
         (parameter (q:ℝ)-2))/(parameter (q:ℝ))^2 := by
  rw [actual_RD_root_scaled k p q hp hq Q0 hQ0 w,
    rd_full_chain_rows (k+1) q hq w,actual_any_target_root k p q hp hq Q0 hQ0]
  have hleft : leftRow q=scaleRow (-(q:ℝ)) (unitLeft q) := rfl
  rw [hleft,rdRows_scale]
  unfold scaleRow
  have hc := native_common_ne (k+1) q hq
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hX : parameter (q:ℝ)≠0 := by unfold parameter; positivity
  field_simp [hc,hqR,hX] <;> ring

end FQHEResearch.JainRDNormalized
