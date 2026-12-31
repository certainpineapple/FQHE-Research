import FQHEResearch.StaticD05Fock
import FQHEResearch.StaticD05Rotate

/-! On degree d, the norm of a linear substitution is bounded by
the d-th power of the Hilbert-Schmidt norm of the single-particle map. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def square (A : Change) : ℝ := ∑ j, ∑ i, (A i j)^2

theorem tensor_chain (d : ℕ) (A : Change) (f : P 4) (j : Fin 4) :
    tensor d (pderiv j (rotate A f)) =
      ∑ i, (A i j : ℂ) • tensor d (rotate A (pderiv i f)) := by
  simp only [chain_rule,map_sum,C_mul',map_smul]

theorem tensor_const (A : Change) (f : P 4) :
    tensor 0 (rotate A f) = tensor 0 f := by
  ext w
  exact rotate_constant A f

theorem contraction (A : Change) (d : ℕ) (f : P 4) :
    ‖tensor d (rotate A f)‖ ^ 2 ≤ square A ^ d * ‖tensor d f‖ ^ 2 := by
  induction d generalizing f with
  | zero => rw [pow_zero,one_mul,tensor_const]
  | succ d ih =>
    rw [norm_step,norm_step,pow_succ',mul_assoc,square,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [tensor_chain]
    apply (array_bound (fun i => A i j) (fun i => tensor d (rotate A (pderiv i f)))).trans
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ih (pderiv i f)

theorem tensor_adjoint (A B : Change) (h : ∀ i j, A i j = B j i) (d : ℕ) (f g : P 4) :
    @inner ℂ _ _ (tensor d (rotate A f)) (tensor d g) =
      @inner ℂ _ _ (tensor d f) (tensor d (rotate B g)) := by
  induction d generalizing f g with
  | zero => rw [tensor_const,tensor_const]
  | succ d ih =>
    rw [inner_step,inner_step]
    simp only [tensor_chain,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,ih,h]
    exact Finset.sum_comm

theorem overlap_sq {A B : Change} (h : ∀ i j, B i j = B j i)
    (d : ℕ) (f g : P 4) :
    ‖@inner ℂ _ _ (tensor d (rotate A f)) (tensor d (rotate B g))‖^2 ≤
      square (compose A B)^d * ‖tensor d f‖^2 * ‖tensor d g‖^2 := by
  rw [← tensor_adjoint B B h,rotate_comp]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (contraction _ _ _) (sq_nonneg _)

end
end FQHEResearch.StaticD05.Four
