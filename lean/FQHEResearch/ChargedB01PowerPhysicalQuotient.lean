import FQHEResearch.ChargedB01PowerComponentQuotient
import FQHEResearch.ChargedPhysicalQuotientZero

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerWCross_center_nonzero (p n : ℕ) (S : Finset ℂ) :
    (chargedPowerWCross p (chargedCenterProduct S) : MvPolynomial (Fin (n+1)) ℂ)≠0 := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) (by
    intro a b h; change (a:ℂ)=(b:ℂ) at h; exact_mod_cast h)
  obtain ⟨w,hw⟩ := S.finite_toSet.exists_not_mem
  intro h
  have hz := congrArg (MvPolynomial.eval (fun _ : Fin (n+1)=>w)) h
  simp only [chargedPowerWCross,map_prod,map_pow,chargedLiftRow_eval_const,map_zero] at hz
  have hn : (chargedCenterProduct S).eval w≠0 := by
    rw [chargedCenterProduct_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz))
  exact (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ hn)) hz


theorem chargedPowerPoleNumerator_constant (p : ℕ) (S : Finset ℂ) :
    chargedPoleNumerator S (fun _=>(2*(p:ℝ)-((p:ℝ)-1)/2)) =
      C (2*(p:ℂ)-chargedPowerC p)*(chargedCenterProduct S).derivative := by
  classical
  rw [chargedCenterProduct_derivative_sum,Finset.mul_sum]
  unfold chargedPoleNumerator chargedPowerC
  apply Finset.sum_congr rfl
  intro w hw
  push_cast
  rfl

theorem chargedPowerProjection_W_quotient_zero {a n : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (Q : (Fin (n+1)→Fin 2 × Fin (a-S.card))→ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (ha : S.card≤a)
    (hQ : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε)
    (hc : a-S.card<n+1 ∨ a-S.card-(n+1)+2≤S.card)
    (hzero : chargedPowerProjection κ (chargedPowerC p)
      (chargedTensorTransform
        (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S) :
          Fin a→Fin (a-S.card)→ℂ)) (n+1) Q)
      (chargedPowerWCross p (chargedCenterProduct S)*(chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p)=0) :
    Q=0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin (n+1)) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ (n+1)
  have hd : (chargedCenterProduct S).natDegree+(a-S.card)≤a := by
    rw [chargedCenterProduct_natDegree]
    omega
  rw [chargedPowerProjection_W_factor p hp κ (chargedPowerC p) _ hd Q _,←chargedPowerPoleNumerator_constant] at hzero
  exact chargedPowerComponent_quotient_residue_zero p hp κ hκ S (fun _=>(2*(p:ℝ)-((p:ℝ)-1)/2))
    (by intro w hw; exact chargedPowerInitialPole_pos p hp) Q R hQ hc
    ((mul_eq_zero.mp hzero).resolve_left (chargedPowerWCross_center_nonzero p n S))

end FQHEResearch
