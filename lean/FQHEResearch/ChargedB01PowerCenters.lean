import FQHEResearch.ChargedB01PowerPairRecurrence
import FQHEResearch.ChargedB01PowerExpansion
import FQHEResearch.ChargedPairCenterStep

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerWCross {q : ℕ} (p : ℕ) (W : ℂ[X]) :
    MvPolynomial (Fin (q+1)) ℂ :=
  ∏ i : Fin (q+1),(chargedLiftRow i W)^(2*p)

theorem chargedPowerWCross_specialize {n : ℕ} (p : ℕ) (W : ℂ[X]) (w : ℂ) :
    chargedPairSpecialize (n+1) w
      (chargedPowerWCross p W : MvPolynomial (Fin (n+3)) ℂ) =
      MvPolynomial.C (W.eval w)^(4*p)*chargedPowerWCross p W := by
  classical
  unfold chargedPowerWCross
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [map_mul,map_pow,map_prod,Fin.succ_zero_eq_one,chargedPairSpecialize_lift_zero,
    chargedPairSpecialize_lift_one,chargedPairSpecialize_lift_tail]
  have hexp : 2*p+2*p = 4*p := by omega
  rw [←mul_assoc,←pow_add,hexp]

theorem chargedPowerWCross_insert {n : ℕ} (p : ℕ) (S : Finset ℂ) (w : ℂ) (hw : w∉S) :
    (chargedPowerWCross p (chargedCenterProduct (insert w S)) : MvPolynomial (Fin (n+1)) ℂ) =
      chargedPowerWCross p (chargedCenterProduct S)*
      (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(2*p)) := by
  classical
  rw [chargedCenterProduct_insert S w hw]
  simp only [chargedPowerWCross,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_C]
  have hx (i : Fin (n+1)) : chargedLiftRow i (X : ℂ[X])=MvPolynomial.X i := by simp [chargedLiftRow]
  simp only [hx,mul_pow,Finset.prod_mul_distrib]
  ring

theorem chargedPowerProjection_Cmul {a q : ℕ} (κ c z : ℂ)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerProjection κ c T (MvPolynomial.C z*H)=
      MvPolynomial.C z*chargedPowerProjection κ c T H := by
  classical
  unfold chargedPowerProjection chargedQPProjectOnList
  simp only [chargedQPSecondRowsApply_Cmul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

theorem chargedPowerProjection_zero_input {a q : ℕ} (κ c : ℂ)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) :
    chargedPowerProjection κ c T 0=0 := by
  classical
  have h := chargedPowerProjection_Cmul κ c 0 T (1:MvPolynomial (Fin (q+1)) ℂ)
  simpa using h

/-- Exact N→N−2 recurrence retaining all previously contracted
pair centers and all remaining original Δ powers. -/
theorem chargedPowerPair_center_step {a n : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ)
    (S : Finset ℂ) (w : ℂ) (hw : w∉S)
    (T : (Fin (n+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPowerPairReduction p (n+1) w
      (chargedPowerProjection κ (chargedPowerC p) T
        (chargedPowerWCross p (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin (n+3)) ℂ)^p))) =
      MvPolynomial.C (chargedPowerPairScalar p κ*((chargedCenterProduct S).eval w)^(4*p))*
        chargedPowerProjection κ (chargedPowerC p)
          (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
          (chargedPowerWCross p (chargedCenterProduct (insert w S))*
            ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p)) := by
  rw [chargedVandermonde_power_two_heads]
  rw [show chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedDifference (0 : Fin (n+3)) 1)^p*chargedPowerPairSpectator p (n+1)) =
      (chargedDifference (0 : Fin (n+3)) 1)^p*
        (chargedPowerWCross p (chargedCenterProduct S)*chargedPowerPairSpectator p (n+1)) by ring]
  rw [chargedPowerPair_recurrence p hp κ w _ T hAlt]
  rw [map_mul,chargedPowerWCross_specialize,chargedPowerPairSpecialize_spectator,
    chargedPowerWCross_insert p S w hw]
  have he : MvPolynomial.C ((chargedCenterProduct S).eval w)^(4*p)*
      chargedPowerWCross p (chargedCenterProduct S)*
        ((∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(2*p))*
          (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p) =
      MvPolynomial.C (((chargedCenterProduct S).eval w)^(4*p))*
        ((chargedPowerWCross p (chargedCenterProduct S)*
          ∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(2*p))*
            (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p) := by
    rw [map_pow]
    ring
  rw [he,chargedPowerProjection_Cmul,map_mul]
  ring

end FQHEResearch
