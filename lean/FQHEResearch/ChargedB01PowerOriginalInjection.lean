import FQHEResearch.ChargedB01PowerBackwardQuotient
import FQHEResearch.ChargedB01PowerPairTerminal
import FQHEResearch.ChargedB01OriginalInjection

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Strong induction on the number of remaining unpaired electrons.
The physical W cross is retained and all old/new kernels are exact. -/
theorem chargedPower_remaining_injective (p : ℕ) (hp : 1≤p) (a : ℕ) (κ : ℂ) (hκ : κ≠0)
    (n : ℕ) (S : Finset ℂ) (ha : a+2≤n+1+2*S.card)
    (T : (Fin (n+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T (chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p))=0) : T=0 := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    cases n with
    | zero => exact chargedPowerBackward_quotient_single p hp κ hκ S ha T hAlt hKer hzero
    | succ n =>
      apply chargedPowerBackward_quotient_many p hp κ hκ S (by omega) T hAlt hKer hzero
      intro w hw
      cases n with
      | zero =>
        exact chargedPowerPair_two_center_terminal p hp κ hκ S w hw T hAlt hzero
      | succ k =>
        let U := chargedContract (chargedEvalCovector 1 w)
          (chargedContract (chargedEvalCovector 0 w) T)
        obtain ⟨hUalt,hUker⟩ := chargedNext_center_common_kernel S w T hAlt hKer
        have hUzero : chargedPowerProjection κ (chargedPowerC p) U (chargedPowerWCross p (chargedCenterProduct (insert w S))*
            ((chargedVandermonde : MvPolynomial (Fin (k+1)) ℂ)^p))=0 := by
          letI : NoZeroDivisors (MvPolynomial (Fin (k+1)) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ (k+1)
          have he := congrArg (chargedPowerPairReduction p (k+1) w) hzero
          rw [chargedPowerPair_center_step p hp κ S w hw T hAlt,map_zero] at he
          have hw0 : (chargedCenterProduct S).eval w≠0 := by
            rw [chargedCenterProduct_eval]
            exact Finset.prod_ne_zero_iff.mpr (fun z hz=>sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz)))
          have hn : MvPolynomial.C (chargedPowerPairScalar p κ*((chargedCenterProduct S).eval w)^(4*p))≠
              (0 : MvPolynomial (Fin (k+1)) ℂ) :=
            MvPolynomial.C_ne_zero.mpr (mul_ne_zero (chargedPowerPairScalar_ne p hp κ hκ) (pow_ne_zero _ hw0))
          exact (mul_eq_zero.mp he).resolve_left hn
        have ha' : a+2≤k+1+2*(insert w S).card := by
          rw [Finset.card_insert_of_not_mem hw]
          omega
        exact ih k (by omega) (insert w S) ha' U hUalt hUker hUzero

theorem chargedPowerWCross_empty (p n : ℕ) :
    (chargedPowerWCross p (chargedCenterProduct (∅ : Finset ℂ)) :
      MvPolynomial (Fin (n+1)) ℂ)=1 := by
  simp [chargedCenterProduct,chargedPowerWCross,chargedLiftRow]

/-- B01 Eq12 exact original physical coefficient map, on alternating
coordinate tensors in the reversible (f,g) row coordinates of Eq13. -/
theorem chargedB01_power_injective (p a q : ℕ) (hp : 1≤p) (ha : a+2≤q+1)
    (κ : ℂ) (hκ : κ≠0)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T
      ((chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^p)=0) : T=0 := by
  classical
  apply chargedPower_remaining_injective p hp a κ hκ q ∅ (by simpa using ha) T hAlt
  · intro w hw
    exact False.elim (Finset.not_mem_empty _ hw)
  · simpa [chargedPowerWCross_empty] using hzero

end FQHEResearch
