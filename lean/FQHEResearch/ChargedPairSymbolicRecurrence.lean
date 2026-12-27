import FQHEResearch.ChargedPairSumReduction

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

theorem chargedPairBasis_reduction_symbolic {a q : ℕ} (κ w : ℂ)
    (r t : Fin 2 × Fin a) (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPairReduction q w
      (chargedBasisRowAt κ 0 r (chargedBasisRowAt κ 1 t
        ((chargedDifference (0 : Fin (q+2)) 1)^2*H)) -
       chargedBasisRowAt κ 0 t (chargedBasisRowAt κ 1 r
        ((chargedDifference (0 : Fin (q+2)) 1)^2*H))) =
      C (4*κ*(chargedEvalCovector 0 w r*chargedEvalCovector 1 w t-
        chargedEvalCovector 0 w t*chargedEvalCovector 1 w r))*chargedPairSpecialize q w H := by
  change chargedPairSpecialize q w (chargedPairExtract 0 1 _) = _
  simp only [chargedPairExtract,chargedBasisRowAt]
  rw [chargedRowAt_pair_coincidence 0 1 (by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega)]
  simp only [map_add,map_sub,map_mul,map_ofNat,chargedPairSpecialize_lift_zero,
    chargedPairSpecialize_collapse]
  have hc := congrArg (fun z : ℂ=>C z*chargedPairSpecialize q w H)
    (chargedPairBasis_scalar κ w r t)
  simpa only [map_add,map_sub,map_mul,map_ofNat] using hc

noncomputable def chargedOrderedPairSymbolic {a q : ℕ} (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) (i j : Fin 2 × Fin a) :
    MvPolynomial (Fin q) ℂ :=
  chargedPairReduction q w (chargedBasisRowAt κ 0 i (chargedBasisRowAt κ 1 j
    ((chargedDifference (0 : Fin (q+2)) 1)^2*H)))

theorem chargedOrderedPairSymbolic_difference {a q : ℕ} (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) (i j : Fin 2 × Fin a) :
    chargedOrderedPairSymbolic κ w H i j-chargedOrderedPairSymbolic κ w H j i =
      C (4*κ*(chargedEvalCovector 0 w i*chargedEvalCovector 1 w j-
        chargedEvalCovector 0 w j*chargedEvalCovector 1 w i))*chargedPairSpecialize q w H := by
  unfold chargedOrderedPairSymbolic
  rw [←map_sub]
  exact chargedPairBasis_reduction_symbolic κ w i j H

theorem chargedOrderedPairSymbolic_sum_reduction {a q : ℕ} (κ w : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ)
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedHeadAlt T)
    (u : Fin q→Fin 2 × Fin a) :
    (∑ j,∑ i,(C (T (Fin.cons i (Fin.cons j u)))*chargedOrderedPairSymbolic κ w H i j)) =
      C (4*κ*chargedContract (chargedEvalCovector 1 w)
        (chargedContract (chargedEvalCovector 0 w) T) u)*chargedPairSpecialize q w H := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  have h := chargedPairSum_antisym_mv T hAlt (chargedOrderedPairSymbolic κ w H) u
  have hscalar := congrArg (C : ℂ→+*MvPolynomial (Fin q) ℂ)
    (chargedPairTensor_coefficient T hAlt κ (chargedEvalCovector 0 w) (chargedEvalCovector 1 w) u)
  simp only [map_sum,map_mul] at hscalar
  simp only [chargedOrderedPairSymbolic_difference,←mul_assoc,←Finset.sum_mul] at h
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
