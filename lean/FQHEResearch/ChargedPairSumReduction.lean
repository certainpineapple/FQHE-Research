import FQHEResearch.ChargedPairReductionCoefficient
import FQHEResearch.ChargedPairTensorCoefficient
import FQHEResearch.FiniteMvPolynomialDomain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

noncomputable def chargedPairReduction (q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+2)) ℂ →ₗ[ℂ] MvPolynomial (Fin q) ℂ where
  toFun p := chargedPairSpecialize q w (chargedPairExtract 0 1 p)
  map_add' p r := by
    simp [chargedPairExtract,chargedPartial_add,map_add]
  map_smul' c p := by
    simp only [chargedPairExtract,Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq,
      chargedPartial_mul,map_add,map_mul,chargedPartial_C,zero_mul,zero_add,
      rename_C,chargedPairSpecialize_C,zero_mul,zero_add]

noncomputable def chargedReducedInput (q : ℕ) (w : ℂ) : MvPolynomial (Fin q) ℂ :=
  (∏ i : Fin q,((X i : MvPolynomial (Fin q) ℂ)-C w)^4)*
    (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2

noncomputable def chargedOrderedPairValue {a : ℕ} (q : ℕ) (κ w : ℂ)
    (i j : Fin 2 × Fin a) : MvPolynomial (Fin q) ℂ :=
  chargedPairReduction q w
    (chargedBasisRowAt κ (0 : Fin (q+2)) i (chargedBasisRowAt κ 1 j
      ((chargedVandermonde : MvPolynomial (Fin (q+2)) ℂ)^2)))

theorem chargedOrderedPairValue_difference {a : ℕ} (q : ℕ) (κ w : ℂ)
    (i j : Fin 2 × Fin a) :
    chargedOrderedPairValue q κ w i j-chargedOrderedPairValue q κ w j i =
      C (4*κ*(chargedEvalCovector 0 w i*chargedEvalCovector 1 w j-
        chargedEvalCovector 0 w j*chargedEvalCovector 1 w i))*chargedReducedInput q w := by
  unfold chargedOrderedPairValue
  rw [←map_sub]
  exact chargedPairBasis_reduction κ w i j

theorem chargedPairSum_antisym_mv {I : Type*} [Fintype I] {q s : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T)
    (K : I→I→MvPolynomial (Fin s) ℂ) (u : Fin q→I) :
    (∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*(K i j-K j i))) =
      2*(∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*K i j)) := by
  classical
  have hswap : (∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*K j i)) =
      -(∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*K i j)) := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hAlt j i u,map_neg]
    ring
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [hswap]
  ring

/-- Exact physical ordered pair sum for a fixed exterior suffix. -/
theorem chargedOrderedPair_sum_reduction {a q : ℕ} (κ w : ℂ)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedHeadAlt T)
    (u : Fin q→Fin 2 × Fin a) :
    (∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*chargedOrderedPairValue q κ w i j)) =
      C (4*κ*chargedContract (chargedEvalCovector 1 w)
        (chargedContract (chargedEvalCovector 0 w) T) u)*chargedReducedInput q w := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  have h := chargedPairSum_antisym_mv T hAlt (chargedOrderedPairValue q κ w) u
  have hscalar := congrArg (C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPairTensor_coefficient T hAlt κ (chargedEvalCovector 0 w) (chargedEvalCovector 1 w) u)
  simp only [map_sum,map_mul] at hscalar
  simp only [chargedOrderedPairValue_difference,←mul_assoc,←Finset.sum_mul] at h
  simp only [map_mul] at h
  rw [hscalar] at h
  apply (mul_left_cancel₀ (show (2 : MvPolynomial (Fin q) ℂ)≠0 by
    have h2 : (C (2:ℂ) : MvPolynomial (Fin q) ℂ)=2 := by simp only [map_ofNat]
    rw [←h2]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num)))
  rw [←h]
  simp only [map_mul,map_ofNat]
  ring

end FQHEResearch
