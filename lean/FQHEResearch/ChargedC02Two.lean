import FQHEResearch.ChargedC02Cleared
import FQHEResearch.ChargedC02Quotient

/-! Paper II, (B.46)–(B.52). With one extra point beyond the
B01 injective range, only the mixed B residues are needed. -/

open Polynomial
namespace FQHEResearch.ChargedC02

variable {a p : ℕ} {κ t u : ℂ} {S : Finset ℂ}

theorem reduced_zero (hp : 1 ≤ p) (ha : a ≤ S.card+1) (Q : Tensor a 2)
    (halt : chargedTensorAlt Q)
    (hpair : ∀ w ∉ S, chargedContract (chargedEvalCovector 1 w)
      (chargedContract (chargedEvalCovector 0 w) Q) = 0)
    (hzero : twoSum p κ (chargedCenterProduct S) Q = 0) (ht : t ∉ S) (hu : u ∉ S)
    (h₁ : (numerator Q t).derivative.eval t = 0)
    (h₂ : (numerator Q u).derivative.eval u = 0) : pair Q (bCov t) (bCov u) = 0 := by
  have hd (w : ℂ) : (numerator Q w).eval w = 0 := neg_fixed (numerator_swap Q halt w w).symm
  rw [← eval_numerator]
  refine diagonal_test _ (fun x => (degree_numerator Q x).trans ha)
    (numerator_swap Q halt) ?_ ?_ ht hu h₁ h₂
  · intro w hw v hv
    by_cases h : v = w
    · rw [h,hd]
    exact response_off (response_zero hp hw Q hzero) v h
      (chargedCenterProduct_eval_eq_zero _ _ hv) (chargedCenterProduct_derivative_ne_zero _ _ hv)
  · intro w hw
    exact response_at (response_zero hp hw Q hzero) (chargedCenterProduct_eval_eq_zero _ _ hw)
      (chargedCenterProduct_derivative_ne_zero _ _ hw) (first_zero Q halt S hpair w) (hd w)

/-- The raw tensor retains all factors of W in its two final slots. -/
theorem residual_zero (hp : 1 ≤ p) (hκ : κ ≠ 0) (ha : a = 2*S.card+1)
    (T : Tensor a 2) (halt : chargedTensorAlt T)
    (hker : ∀ w ∈ S, ∀ b : Fin 2, chargedContract (chargedEvalCovector b w) T = 0)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T
      (chargedPowerWCross p (chargedCenterProduct S) * chargedVandermonde ^ p) = 0)
    (ht : t ∉ S) (hu : u ∉ S)
    (h₁ : pair T (bCov t) (bJet t) = 0) (h₂ : pair T (bCov u) (bJet u) = 0) :
    pair T (bCov t) (bCov u) = 0 := by
  letI : NoZeroDivisors Poly₂ := finiteMvPolynomial_noZeroDivisors ℂ 2
  have hs : S.card < a := by omega
  have hd : (chargedCenterProduct S).natDegree + (a-S.card) ≤ a := by
    rw [chargedCenterProduct_natDegree]
    omega
  obtain ⟨Q,hQ⟩ := chargedJoint_W_quotient S hs 1 T halt hker
  have hAlt : chargedTensorAlt Q := by
    apply chargedTensorTransform_alt_inverse _ (chargedJointW_matrix_injective S hs) 2
    rwa [hQ]
  have hpair (w : ℂ) (hw : w ∉ S) : chargedContract (chargedEvalCovector 1 w)
      (chargedContract (chargedEvalCovector 0 w) Q) = 0 :=
    chargedJointW_fresh_pair_zero S hs Q 1 0 w hw (by
      rw [hQ]
      exact chargedPowerPair_two_center_terminal p hp κ hκ S w hw T halt hzero)
  have hz : twoSum p κ (chargedCenterProduct S) Q = 0 := by
    rw [← hQ,chargedPowerProjection_W_factor p hp κ (chargedPowerC p) _ hd Q _] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (chargedPowerWCross_center_nonzero p 1 S)
  rw [pair_pullback hd T Q hQ,reduced_zero hp (by omega) Q hAlt hpair hz ht hu
    (jet_pullback hd T Q hQ hAlt (chargedCenterProduct_eval_ne_zero_off _ _ ht) h₁)
    (jet_pullback hd T Q hQ hAlt (chargedCenterProduct_eval_ne_zero_off _ _ hu) h₂),mul_zero]

end FQHEResearch.ChargedC02
