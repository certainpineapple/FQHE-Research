import FQHEResearch.JainA05DetectorDet
import FQHEResearch.ChargedB02QPWeightedGroupFactor
import FQHEResearch.ChargedB01PowerExpansion

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q p : ℕ}

noncomputable def J (q p : ℕ) (W : Polynomial ℂ) : P q :=
  chargedQPWeight (q+1) W * chargedVandermonde ^ p

theorem J_one (q p : ℕ) : J q p 1 = chargedVandermonde ^ p := by
  simp [J,chargedQPWeight]

theorem J_step (q p : ℕ) (W : Polynomial ℂ) :
    J (q+2) p W = (chargedDifference 0 1)^p *
      (chargedQPWeight (q+3) W * chargedPowerPairSpectator p (q+1)) := by
  rw [J,chargedVandermonde_power_two_heads,mul_left_comm]

theorem J_reduce (q p : ℕ) (w : ℂ) (W : Polynomial ℂ) :
    chargedPairSpecialize (q+1) w
      (chargedQPWeight (q+3) W * chargedPowerPairSpectator p (q+1)) =
      (W.eval w)^2 • J q p (W * factor w (2*p)) := by
  rw [map_mul,chargedQPWeight_pairSpecialize,chargedPowerPairSpecialize_spectator,
    J,chargedQPWeight_mul,factor,chargedQPWeight_centerPower,Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  ring

theorem det_smul (a : ℂ) (H : P q) (t : Fin (q+1) → Row) :
    det (a • H) t = a • det H t := by
  simp only [det,sweepRows_apply,JainA05RowPermutation.sweep_smul,Finset.smul_sum,
    smul_smul,mul_comm a]

theorem weighted_read (hp : 1 ≤ p) (τ : Perm (Fin 3)) (w : ℂ)
    (z : Fin (q+1) → ℂ) (d : Exp q) (W r : Polynomial ℂ)
    (t : Fin (q+1) → Row) (ht : ∀ i, High p w (t i)) :
    let R := dedicated p w r
    atPair (leftOrder p τ) (rightOrder p τ) w z d
      (det (J (q+2) p W) (prepend (E R) (prime p R) t)) =
      (edge p τ * (2 * (r.eval w)^2 * (W.eval w)^2)) *
        coeff d (shift z (det (J q p (W * factor w (2*p))) t)) := by
  dsimp only
  rw [J_step,head_det hp τ w z d r t ht,J_reduce,det_smul,map_smul,coeff_smul,
    smul_eq_mul]
  ring

end FQHEResearch.JainA05Detector
