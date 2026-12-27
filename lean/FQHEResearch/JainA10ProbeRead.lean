import FQHEResearch.JainA10ProbeRows
import FQHEResearch.JainA05DetectorMeasurement

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

variable {q p : ℕ}

/-- The multiplicative factor in f_w of (A.7). -/
noncomputable def multiplier (p : ℕ) (w : Fin (q+1) → ℂ) : P q :=
  ∏ i : Fin (q+1), ∏ j, (MvPolynomial.X i - MvPolynomial.C (w j)) ^ (3*p+2)

theorem multiplier_eq (p : ℕ) (w : Fin (q+1) → ℂ) :
    multiplier p w = ∏ i : Fin (q+1), chargedLiftRow i (Q w ^ (3*p+2)) := by
  unfold multiplier
  refine Finset.prod_congr rfl fun i _ => ?_
  let f : ℂ[X] →+* P q := eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  change _ = f (Q w ^ (3*p+2))
  simp only [map_pow,Q,map_prod,Finset.prod_pow,map_sub]
  simp [f]

theorem sweep_corrected (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row) :
    sweepRows (J q p (G p w)) (active p w ∘ R) =
      multiplier p w * sweepRows (chargedVandermonde ^ p) R := by
  change sweepRows ((∏ i, chargedLiftRow i (G p w)) * _) _ = _
  rw [← sweep_right_family _ (fun _ => G p w),multiplier_eq,
    ← sweep_left_family _ (fun _ => Q w ^ (3*p+2))]
  simp only [Function.comp_apply,corrected hp]

theorem det_corrected (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row) :
    det (J q p (G p w)) (active p w ∘ R) = multiplier p w * localDet p R := by
  rw [← det_apply,det,det,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Function.comp_assoc,sweep_corrected hp,mul_smul_comm]

noncomputable def scalar (p : ℕ) (w : Fin (q+1) → ℂ) : ℂ :=
  (count p)^(q+1) * amplitude p (q+1) w (remainder p w) 1

theorem scalar_ne (p : ℕ) (w : Fin (q+1) → ℂ) (hw : Function.Injective w) :
    scalar p w ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) (amplitude_ne w _ hw (remainder_ne p w hw) 1 ?_)
  · unfold count
    split <;> norm_num
  · intro i
    simp

theorem read (hp : 1 ≤ p) (w : Fin (q+1) → ℂ) (R : Fin (q+1) → Row)
    (h : P q →ₗ[ℂ] P q) (A : P (ambient q) →ₗ[ℂ] P (ambient q))
    (ha : ActsOn (split q) h A) :
    detector p w (A (probe p w R)) =
      scalar p w * MvPolynomial.eval w (h (multiplier p w * localDet p R)) := by
  rw [probe,probeRows,measurement hp w _ (active p w ∘ R) (remainder_high p w)
    (fun i j => active_high p w i (R j)) h A ha,det_corrected hp]
  rfl

end FQHEResearch.JainA10Probe
