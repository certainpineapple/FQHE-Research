import FQHEResearch.JainA05ProbeCancellation
import FQHEResearch.JainA05ProbeSpan
import FQHEResearch.JainA10WindowSize
import FQHEResearch.JainA05LocalOrders

/-! Paper I, §12 and Appendix A. The hypothesis of the finite-sphere
separation argument follows from the full signed eigenvalue equation. -/

open MvPolynomial
namespace FQHEResearch.JainA05ProbeWindow
open JainA02RelativeIdeal JainA02OriginalEq13 JainA01OriginalHamiltonian
open JainA05RankStability.Exterior JainA05LocalRows JainA05LocalOrders
open JainA05Detector JainA05LocalAction JainA05ProbeTerms JainA05BodySum
open JainA05ProbeCancellation JainA05ProbeSpan JainA10Window

variable {k p T q : ℕ}

theorem layout {n r : ℕ} (h : r+1 < n+1) : ∃ u, Nonempty (Split n u r) := by
  refine ⟨n-(r+1), ⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

theorem detector_on_window (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : Ready k p T q)
    {h : ∀ j, Action j} {Y : Finset (Fin (N k+1)) → P (N k)}
    (hy : OnState (q+1) h (physicalNative k p) Y) {b E : ℂ}
    (he : b • physicalNative k p + ∑ S ∈ bodySets (N k) (q+1), Y S =
      E • physicalNative k p) (w : Fin (q+1) → ℂ)
    (F : P (ambient q)) (hF : F ∈ U (ambient q) p)
    (ht : F.totalDegree ≤ JainA10Probe.window q p T) :
    detector p w (extend (split q) (h q) F) = 0 := by
  have ha : ambient q+1 = 3*(q+1) := by unfold ambient; omega
  obtain ⟨u,⟨e⟩⟩ := layout (show ambient q+1 < N k+1 by rw [ha]; exact hr.size)
  refine vanish_window hp e _ ?_ ((detector p w).comp (extend (split q) (h q)))
    (fun d => isolate hp hq e d w (U_le_K _ _ hp (physicalNative_U k p)) hy he) F hF ht
  intro t ht
  rw [ha]
  exact hr.slice t ht

end FQHEResearch.JainA05ProbeWindow
