import FQHEResearch.JainA10SeparationPoles
import FQHEResearch.JainA10SeparationHighest

/-! Paper I, ending of (A.12). The proof via the displayed matrix,
independent of the direct dual elimination used in highest_zero. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open JainA02FluxBasis

variable {q F d m r : ℕ} {u : FluxSpace q F}

/-- The polynomial orbit is identically zero. In particular the
constant coefficient vanishes at every admissible configuration. -/
theorem zero_orbit_matrix (hu : Channel m u) (hq : 1 ≤ q) (hd : d+2*m = (q+1)*F)
    (ha : q*r ≤ F-m) (hr : (q+1)*r ≤ d)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      MvPolynomial.eval w (lift d u (nodes w r)).val = 0)
    {w : Fin (q+1) → ℂ} (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0) :
    orbit F w u.val = 0 := by
  obtain ⟨b,hb⟩ := orbit_expansion hu hd hr hz hw hn
  let g := fun i => ∑ j : Fin r, C (b (i,j)) * jetColumn d j.val (w i)
  have hg (i) : g i ∈ jetSpace d r (w i) := jetSpace_iff.mpr ⟨fun j => b (i,j), rfl⟩
  have hp (h) : X^(q*r) ∣ (∑ i, g i).comp (C (pole (w h))+X) := by
    have H := pole_order hu hd ha w h (hn h)
    rw [shifted_pencil, pencil_orbit hu hd, hb] at H
    exact H
  rw [hb]
  exact Finset.sum_eq_zero (fun i _ => two_poles hq hw hn hr g hg hp i)

theorem highest_zero_matrix (hu : Channel m u) (hq : 1 ≤ q) (hd : d+2*m = (q+1)*F)
    (ha : q*r ≤ F-m) (hr : (q+1)*r ≤ d)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      MvPolynomial.eval w (lift d u (nodes w r)).val = 0) : u = 0 := by
  apply Subtype.ext
  apply generic_zero
  intro w hw hn
  have h := coeff_orbit w u 0
  rw [zero_orbit_matrix hu hq hd ha hr hz hw hn,coeff_zero,mul_zero] at h
  exact h.symm

end
end FQHEResearch.JainA10Separation
