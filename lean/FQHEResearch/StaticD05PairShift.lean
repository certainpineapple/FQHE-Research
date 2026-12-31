import FQHEResearch.StaticD05Contact
import FQHEResearch.StaticD04Ladder

/-! The actual zeroth and first holomorphic relative coefficients
for arbitrary particle number, not a four-particle chart surrogate. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable {n : ℕ}

def pairCenterEval (i j : Fin n) (z : Fin n → ℂ) : P n →+* ℂ :=
  eval (fun k => if k=i ∨ k=j then z i else z k)

def pairDiff (i j : Fin n) : P n →ₗ[ℂ] P n :=
  (pderiv j).toLinearMap - (pderiv i).toLinearMap

theorem pair_diff_apply (i j : Fin n) (f : P n) :
    pairDiff i j f = pderiv j f - pderiv i f := rfl

private theorem pair_zero_X (i j : Fin n) (z : Fin n → ℂ) (k : Fin n) :
    (atPair i j z (X k)).coeff 0 = Polynomial.C (pairCenterEval i j z (X k)) := by
  rw [atPair,eval₂Hom_X',pairCenterEval,eval_X,point]
  split_ifs <;> simp_all [StaticD01.Plane.c]

private theorem pair_one_X {i j : Fin n} (hne : i ≠ j) (z : Fin n → ℂ) (k : Fin n) :
    (atPair i j z (X k)).coeff 1 = Polynomial.C (pairCenterEval i j z (pairDiff i j (X k))) := by
  rw [atPair,eval₂Hom_X',point,pair_diff_apply]
  split_ifs <;> simp_all [pairCenterEval,StaticD01.Plane.c,pderiv_X,Pi.single_apply]

theorem pair_shift_zero (i j : Fin n) (z : Fin n → ℂ) (f : P n) :
    (atPair i j z f).coeff 0 = Polynomial.C (pairCenterEval i j z f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atPair,pairCenterEval]
  | add _ _ a b => simp only [map_add,Polynomial.coeff_add,a,b]
  | mul_X f k h =>
    simp only [map_mul,Polynomial.mul_coeff_zero,h,pair_zero_X]

theorem pair_shift_one {i j : Fin n} (hne : i ≠ j) (z : Fin n → ℂ) (f : P n) :
    (atPair i j z f).coeff 1 = Polynomial.C (pairCenterEval i j z (pairDiff i j f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atPair,pairDiff,pairCenterEval]
  | add _ _ a b => simp only [map_add,Polynomial.coeff_add,a,b]
  | mul_X f k h =>
    have hd : pairDiff i j (f*X k) = f * pairDiff i j (X k) + pairDiff i j f * X k := by
      simp only [pair_diff_apply,pderiv_mul]
      ring
    rw [map_mul,Polynomial.mul_coeff_one,pair_shift_zero,pair_one_X hne,h,
      pair_zero_X,hd]
    simp only [map_add,map_mul]

end
end FQHEResearch.StaticD05
