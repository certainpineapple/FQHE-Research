import FQHEResearch.ChargedB01PowerPhysicalQuotient
import FQHEResearch.ChargedBackwardQuotient

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerBackward_quotient_single {a : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (ha : a+2≤1+2*S.card)
    (T : (Fin 1→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T (chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 1) ℂ)^p))=0) : T=0 := by
  classical
  by_cases hs : S.card<a
  · obtain ⟨Q,hQ⟩ := chargedJoint_W_quotient S hs 0 T hAlt hKer
    have hv : (chargedVandermonde : MvPolynomial (Fin 1) ℂ)=1 := chargedVandermonde_one
    let R := fun ε : Fin 1→Fin 2=>chargedComponentMvPolynomial Q ε
    have hR : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε := by
      intro ε
      simp [hv,R]
    have hz := chargedPowerProjection_W_quotient_zero p hp κ hκ S Q R (by omega) hR
      (Or.inr (by omega)) (by rw [hQ]; exact hzero)
    rw [←hQ,hz,chargedTensorTransform_zero]
  · exact chargedHeadKernel_saturated S (by omega) T hKer

theorem chargedPowerBackward_quotient_many {a q : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (ha : a+2≤q+2+2*S.card)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T (chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^p))=0)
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
    have hz := chargedPowerProjection_W_quotient_zero p hp κ hκ S Q R (by omega) hR hc
      (by rw [hQ]; exact hzero)
    rw [←hQ,hz,chargedTensorTransform_zero]
  · exact chargedHeadKernel_saturated S (by omega) T hKer

end FQHEResearch
