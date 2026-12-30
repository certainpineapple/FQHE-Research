import FQHEResearch.ChargedC02Interpolation
import FQHEResearch.ChargedB01PowerOriginalInjection

/-! Paper II, (B.46). The two remaining rows in the B01 coordinates.
B is the derivative coefficient. We keep the second column as a
polynomial so the coincident value can be read by differentiation. -/

open Polynomial
namespace FQHEResearch.ChargedC02
noncomputable section

abbrev Label (a : ℕ) := Fin 2 × Fin a
abbrev Tensor (a n : ℕ) := (Fin n → Label a) → ℂ

variable {a : ℕ} (T : Tensor a 2)

def bCov (x : ℂ) (i : Label a) := (chargedPowerBasisB i).eval x
def bJet (x : ℂ) (i : Label a) := (chargedPowerBasisB i).derivative.eval x

def pair (L R : Label a → ℂ) : ℂ :=
  chargedContract R (chargedContract L T) Fin.elim0

def outer (w : ℂ) (i : Label a) :=
  chargedContract (bCov w) T (Fin.cons i Fin.elim0)

def numerator (w : ℂ) : ℂ[X] := ∑ i, C (outer T w i) * chargedPowerBasisB i
def first (w : ℂ) : ℂ[X] := ∑ i, C (outer T w i) * chargedBasisF i

theorem eval_numerator (w y : ℂ) : (numerator T w).eval y = pair T (bCov w) (bCov y) := by
  rw [numerator,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,mul_comm]
  rfl

theorem derivative_numerator (w y : ℂ) :
    (numerator T w).derivative.eval y = pair T (bCov w) (bJet y) := by
  rw [numerator,map_sum,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul,eval_mul,eval_C,mul_comm]
  rfl

theorem degree_numerator (w : ℂ) : (numerator T w).natDegree ≤ a := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply le_trans (natDegree_C_mul_le _ _)
  have h := i.2.isLt
  unfold chargedPowerBasisB chargedPhysicalRowB
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · unfold chargedBasisG
    split <;> simp [h.le]
  · apply le_trans natDegree_mul_le
    unfold chargedBasisF
    split <;> simp only [natDegree_X,natDegree_zero,natDegree_X_pow] <;> omega

theorem numerator_swap (ha : chargedTensorAlt T) (x y : ℂ) :
    (numerator T x).eval y = -(numerator T y).eval x := by
  rw [eval_numerator,eval_numerator]
  exact congrFun (chargedContract_anticommute T (chargedTensorAlt_to_head T ha) _ _) Fin.elim0

theorem first_zero (ha : chargedTensorAlt T) (S : Finset ℂ)
    (hpair : ∀ w ∉ S, chargedContract (chargedEvalCovector 1 w)
      (chargedContract (chargedEvalCovector 0 w) T) = 0) (w : ℂ) :
    (first T w).eval w = 0 := by
  have h (b : Fin 2) : pair T (chargedEvalCovector b w) (chargedEvalCovector 0 w) = 0 := by
    change chargedContract _ _ _ = 0
    rw [← chargedPairDiagonalPolynomial_eval,chargedPairDiagonalPolynomial_zero T ha S hpair,
      eval_zero]
  have he : (first T w).eval w = pair T (chargedEvalCovector 1 w) (chargedEvalCovector 0 w)
      - w * pair T (chargedEvalCovector 0 w) (chargedEvalCovector 0 w) := by
    simp only [first,outer,bCov,pair,eval_finset_sum,eval_mul,eval_C,chargedBasisF_eval,
      chargedContract,chargedPowerBasis_Beval,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,h,h,mul_zero,sub_zero]

end
end FQHEResearch.ChargedC02
