import FQHEResearch.ChargedPhysicalQuotientZero
import FQHEResearch.ChargedTwoParticleTerminal
import FQHEResearch.ChargedWFreshContraction
import FQHEResearch.ChargedJointQuotient
import FQHEResearch.ChargedTransformPermutation
import FQHEResearch.ChargedResidueOneBase

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedHeadKernel_saturated {a n : ℕ} (S : Finset ℂ) (ha : a≤S.card)
    (T : (Fin (n+1)→Fin 2 × Fin a)→ℂ)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0) : T=0 := by
  classical
  by_cases ha0 : a=0
  · subst a
    funext u
    exact Fin.elim0 (u 0).2
  have hz (b : Fin 2) (u : Fin n→Fin 2 × Fin a) : chargedSlotPolynomial T b u=0 := by
    by_contra hn
    obtain ⟨R,hR,hEq,hdeg⟩ := chargedCenterProduct_division_degree S _ (by
      intro w hw
      rw [chargedSlotPolynomial_eval,hKer w hw b]
      rfl) hn
    have hbound := chargedSlotPolynomial_natDegree (Nat.pos_of_ne_zero ha0) T b u
    omega
  funext v
  have he := congrArg (fun p : ℂ[X]=>p.coeff (v 0).2.val) (hz (v 0).1 (Fin.tail v))
  change (chargedSlotPolynomial T (v 0).1 (Fin.tail v)).coeff (v 0).2.val=(0 : ℂ[X]).coeff (v 0).2.val at he
  rw [chargedSlotPolynomial_eq_coeff,chargedCoefficientPolynomial_coeff,coeff_zero] at he
  have hv : Fin.cons ((v 0).1,(v 0).2) (Fin.tail v) = v := by
    rw [Prod.mk.eta,Fin.cons_self_tail]
  rw [hv] at he
  exact he

theorem chargedJointW_matrix_injective {a : ℕ} (S : Finset ℂ) (ha : S.card<a) :
    Function.Injective (chargedMatrixApply
      (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S) :
        Fin a→Fin (a-S.card)→ℂ))) := by
  have hd : (chargedCenterProduct S).natDegree+(a-S.card)≤a := by
    rw [chargedCenterProduct_natDegree]
    omega
  obtain ⟨N,hN⟩ := chargedMultiplyMatrix_left_inverse (chargedCenterProduct S)
    (chargedCenterProduct_ne_zero S) (by omega) hd
  intro x y h
  have he := congrArg (chargedMatrixApply (chargedBlockMatrix N)) h
  rw [chargedBlockMatrix_left_inverse _ N hN x,chargedBlockMatrix_left_inverse _ N hN y] at he
  exact he

theorem chargedBackward_quotient_single {a : ℕ} (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (ha : a+2≤1+2*S.card)
    (T : (Fin 1→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedProjectionLinear κ T (chargedWCross (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 1) ℂ)^2))=0) : T=0 := by
  classical
  by_cases hs : S.card<a
  · obtain ⟨Q,hQ⟩ := chargedJoint_W_quotient S hs 0 T hAlt hKer
    have hv : (chargedVandermonde : MvPolynomial (Fin 1) ℂ)=1 := chargedVandermonde_one
    let R := fun ε : Fin 1→Fin 2=>chargedComponentMvPolynomial Q ε
    have hR : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε := by
      intro ε
      simp [hv,R]
    have hz := chargedProjection_W_quotient_zero κ hκ S Q R (by omega) hR
      (Or.inr (by omega)) (by rw [hQ]; exact hzero)
    rw [←hQ,hz,chargedTensorTransform_zero]
  · exact chargedHeadKernel_saturated S (by omega) T hKer

theorem chargedBackward_quotient_many {a q : ℕ} (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (ha : a+2≤q+2+2*S.card)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedProjectionLinear κ T (chargedWCross (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^2))=0)
    (hNext : ∀ w∉S,chargedContract (chargedEvalCovector 1 w)
      (chargedContract (chargedEvalCovector 0 w) T)=0) : T=0 := by
  classical
  by_cases hs : S.card<a
  · obtain ⟨Q,hQ⟩ := chargedJoint_W_quotient S hs (q+1) T hAlt hKer
    have hAltQ : chargedTensorAlt Q := by
      apply chargedTensorTransform_alt_inverse _ (chargedJointW_matrix_injective S hs) (q+2)
      rwa [hQ]
    have hNextQ (w : ℂ) (hw : w∉S) :
        chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) Q)=0 :=
      chargedJointW_fresh_pair_zero S hs Q 1 0 w hw (by rw [hQ]; exact hNext w hw)
    have hD (ε : Fin (q+2)→Fin 2) : chargedVandermonde ∣ chargedComponentMvPolynomial Q ε :=
      chargedComponent_delta_divides Q hAltQ ε
        (fun b c u=>chargedPairDiagonalPolynomial_zero Q hAltQ S hNextQ b c u)
    choose R hR using hD
    have hc : a-S.card<q+2 ∨ a-S.card-(q+2)+2≤S.card := by omega
    have hz := chargedProjection_W_quotient_zero κ hκ S Q R (by omega) hR hc
      (by rw [hQ]; exact hzero)
    rw [←hQ,hz,chargedTensorTransform_zero]
  · exact chargedHeadKernel_saturated S (by omega) T hKer

end FQHEResearch
