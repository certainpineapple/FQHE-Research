import FQHEResearch.JainA10SeparationLift
import FQHEResearch.ChargedB02DistinctCenterNonzero

/-! Paper I, (A.9)–(A.12). Full separation of a highest vector from
its diagonal tests. No regularity or interpolation hypothesis remains. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F m d r : ℕ} {u : FluxSpace q F}

theorem shifted_pencil (L : ℂ[X] →ₗ[ℂ] ℂ) (d : ℕ) (s : ℂ) :
    pencil L d (1+C s*X) X = (pencil L d 1 X).comp (C s+X) := by
  apply eq_of_infinite_eval_eq
  refine (infinite_affine 0).mono ?_
  intro t _
  simp only [Set.mem_setOf_eq, eval_comp, eval_pencil, eval_add, eval_C, eval_X, map_add]
  ring_nf

theorem pole_order (hu : Channel m u) (hd : d+2*m = (q+1)*F)
    (ha : q*r ≤ F-m) (w : Fin (q+1) → ℂ) (h : Fin (q+1)) (hn : w h ≠ 0) :
    X^(q*r) ∣ pencil (measure d u w) d (1+C (pole (w h))*X) X := by
  obtain ⟨b,hb⟩ := orbit_dvd hu ha w h
  rw [shifted_pencil, pencil_orbit hu hd, hb, mul_comp, pow_comp, add_comp, one_comp,
    mul_comp, C_comp, X_comp]
  have he : 1+C (w h)*(C (pole (w h))+X) = X*C (w h) := by
    rw [mul_add, ← map_mul, pole, mul_neg, mul_inv_cancel₀ hn, map_neg, map_one]
    ring
  rw [he,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem generic_zero {f : P q}
    (hf : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) → MvPolynomial.eval w f = 0) :
    f = 0 := by
  letI : NoZeroDivisors (P q) := finiteMvPolynomial_noZeroDivisors ℂ _
  let g : P q := chargedVandermonde * ∏ i, MvPolynomial.X i
  have hg : g ≠ 0 := mul_ne_zero (chargedB02Delta_nonzero _)
    (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
  suffices h : g*f = 0 from (mul_eq_zero.mp h).resolve_left hg
  apply chargedMv_eval_zero
  intro w
  rw [map_mul]
  by_cases hw : MvPolynomial.eval w g = 0
  · rw [hw, zero_mul]
  unfold g at hw
  rw [map_mul, map_prod] at hw
  have hi := (chargedB02Delta_eval_ne_zero_iff w).mp (left_ne_zero_of_mul hw)
  have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)
  rw [hf w hi (fun i => by simpa using hn i (Finset.mem_univ i)), mul_zero]

/-- The diagonal relation (A.9) alone forces the output vector to
vanish. Here k=q+1, F is the flux and d=kF-2m. -/
theorem highest_zero (hu : Channel m u) (hq : 1 ≤ q) (hd : d+2*m = (q+1)*F)
    (ha : q*r ≤ F-m) (hr : (q+1)*r ≤ d)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      MvPolynomial.eval w (lift d u (nodes w r)).val = 0) : u = 0 := by
  apply Subtype.ext
  apply generic_zero
  intro w hw hn
  have h := separated_inputs (lift_powers hu hd) hr hz hw hn
  have hm := separate_nodes hq hw hn hr h (fun i => pole_order hu hd ha w i (hn i)) 1 (by simp)
  rwa [measure_apply, lift_one] at hm

end
end FQHEResearch.JainA10Separation
