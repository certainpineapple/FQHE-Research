import FQHEResearch.JainA10SeparationInvariant
import FQHEResearch.JainA10SeparationMatrixProof
import FQHEResearch.JainA10Probe
import FQHEResearch.JainA10WindowSize

/-! Paper I, A10. Interface between the finite-window detector and
the physical angular-momentum descent. The polynomial operator h is
only required to agree with the physical operator within the cap. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02HighestWeightDegree
open JainA02PhysicalHilbert JainA02OriginalEq13 JainA05LocalRows JainA05Cutoff
open JainA05RankStability.Exterior JainA05Detector

variable {q F m k p T : ℕ} {A : Operator q F}
  {h : P q →ₗ[ℂ] P q} {B : P (ambient q) →ₗ[ℂ] P (ambient q)}

theorem Channel.homogeneous {v : FluxSpace q F} (hv : Channel m v) :
    IsHomogeneous v.val m := by
  intro d hd
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  rw [degree_eq_sum]
  exact euler_eigen_degree _ _ _ hv.euler d hd

/-- The polynomial version of (A.7), only required on highest weights. -/
theorem diagonal_of_polynomial
    (he : ∀ v : FluxSpace q F, h v.val = (A v).val)
    (ht : ∀ m ≤ T, ∀ v ∈ Ugrade q p m, clusterRaise Finset.univ v = 0 →
      ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
        eval w (h (v * JainA10Probe.multiplier p w)) = 0) :
    DiagonalTests A (U q p) T (3*p+2) := by
  intro m hm v hv hch w hw hn f hf
  rw [← he f, hf]
  exact ht m hm v.val ⟨hv,hch.homogeneous⟩ (congrArg Subtype.val hch.1) w hw hn

theorem diagonal_of_detector (hp : 1 ≤ p)
    (he : ∀ v : FluxSpace q F, h v.val = (A v).val) (ha : ActsOn (split q) h B)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      ∀ f ∈ U (ambient q) p, f.totalDegree ≤ JainA10Probe.window q p T →
        detector p w (B f) = 0) :
    DiagonalTests A (U q p) T (3*p+2) := by
  apply diagonal_of_polynomial he
  intro m hm v hv _ w hw hn
  exact JainA10Probe.detect hp w hw h B ha hv hm (hz w hw hn)

/-- One local step at the closed-shell flux. Higher body orders are
used only upstream in establishing the vanishing detector. -/
theorem local_zero_of_detector {A : Operator q (flux k p)}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : JainA10Window.Ready k p T q)
    (hA : Rotational A) (hcut : Truncated Finset.univ T (transport A))
    (he : ∀ v : FluxSpace q (flux k p), h v.val = (A v).val) (ha : ActsOn (split q) h B)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      ∀ f ∈ U (ambient q) p, f.totalDegree ≤ JainA10Probe.window q p T →
        detector p w (B f) = 0)
    (v : FluxSpace q (flux k p)) (hv : v.val ∈ U q p) : A v = 0 :=
  local_zero (e:=3*p+2) hp hq hr.degree hr.orbit hA hcut
    (diagonal_of_detector hp he ha hz) v hv

end FQHEResearch.JainA10Separation
