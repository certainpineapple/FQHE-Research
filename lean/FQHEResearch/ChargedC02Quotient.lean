import FQHEResearch.ChargedC02Readout

/-! Dividing by W in the two free columns preserves diagonal
vanishing of the B jet away from the paired centres. -/

open Polynomial
namespace FQHEResearch.ChargedC02
noncomputable section

variable {a d : ℕ} {W : ℂ[X]}

def block (W : ℂ[X]) : Label a → Label d → ℂ :=
  chargedBlockMatrix (chargedMultiplyMatrix W)

theorem b_pullback (ha : W.natDegree+d ≤ a) (x : ℂ) :
    (fun i : Label d => ∑ j : Label a, bCov x j * block W j i) =
      fun i => W.eval x * bCov x i := by
  funext i
  simp only [bCov,chargedPowerBasis_Beval,block,sub_mul,Finset.sum_sub_distrib,mul_assoc,
    ← Finset.mul_sum,chargedEvalCovector_W_pullback W ha]
  ring

theorem pair_pullback (ha : W.natDegree+d ≤ a) (T : Tensor a 2) (Q : Tensor d 2)
    (hQ : chargedTensorTransform (block W) 2 Q = T) (x y : ℂ) :
    pair T (bCov x) (bCov y) = W.eval x * W.eval y * pair Q (bCov x) (bCov y) := by
  rw [pair,← hQ,chargedContract_transform _ _ 1,chargedContract_transform _ _ 0,
    b_pullback ha,b_pullback ha,chargedTensorTransform]
  have h : chargedContract (fun i => W.eval x * bCov x i) Q =
      fun u => W.eval x * chargedContract (bCov x) Q u :=
    funext fun u => chargedContract_scale_covector _ _ _ _
  rw [chargedContract_scale_covector,h,chargedContract_scale_tensor,pair]
  ring

theorem jet_pullback (ha : W.natDegree+d ≤ a) (T : Tensor a 2) (Q : Tensor d 2)
    (hQ : chargedTensorTransform (block W) 2 Q = T) (halt : chargedTensorAlt Q)
    {x : ℂ} (hx : W.eval x ≠ 0) (hj : pair T (bCov x) (bJet x) = 0) :
    (numerator Q x).derivative.eval x = 0 := by
  have hf : numerator T x = C (W.eval x)*W*numerator Q x := by
    apply eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono ?_
    intro y _
    simp only [Set.mem_setOf_eq,eval_mul,eval_C,eval_numerator]
    exact pair_pullback ha T Q hQ x y
  have h0 := neg_fixed (numerator_swap Q halt x x).symm
  rw [← derivative_numerator,hf,derivative_mul,eval_add,eval_mul,h0,mul_zero,zero_add,
    eval_mul,eval_mul,eval_C] at hj
  exact (mul_eq_zero.mp hj).resolve_left (mul_ne_zero hx hx)

end
end FQHEResearch.ChargedC02
