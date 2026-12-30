import FQHEResearch.LaughlinE05Wedge
import FQHEResearch.LaughlinE05Contract

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
open FQHEResearch.LaughlinE04 (P delta)
noncomputable section

variable {a L : ℕ}

theorem cofactor_test (x : State (a+1) L) (i : Fin (a+1)) (p : ℕ)
    (u : Sym a) (v : Sym (a+1)) :
    x.val (cofactor i * X i ^ p * rename i.succAbove u.val * v.val) =
    (-1 : ℝ)^a * x.val (X 0 ^ p * rename Fin.succ (delta a * u.val) * v.val) := by
  let σ := i.cycleRange.symm
  have he : σ ∘ Fin.succ = i.succAbove := by funext j; simp [σ]
  have hs : sgn σ = (-1 : ℝ) ^ i.val := by
    simp [sgn,σ,Fin.sign_cycleRange]
  have hren (w : P a) :
      rename σ (X 0 ^ p * rename Fin.succ w * v.val) =
      X i ^ p * rename i.succAbove w * v.val := by
    rw [map_mul,v.property σ,map_mul,map_pow,rename_X,
      show σ 0 = i by simp [σ],rename_rename,he]
  have ht : cofactor i * X i ^ p * rename i.succAbove u.val * v.val =
      ((-1 : ℝ)^(i.val+a)) • rename σ
        (X 0 ^ p * rename Fin.succ (delta a * u.val) * v.val) := by
    rw [hren,cofactor,map_mul,smul_eq_C_mul,map_pow,map_neg,map_one]
    ring
  rw [ht,map_smul,x.property.1,smul_eq_mul,pow_add,← mul_assoc,← hs,
    mul_right_comm (sgn σ),sgn_sq,one_mul]

theorem transfer_test (x : State (a+1) L) (k r p : ℕ) (v : Sym (a+1)) :
    theta (a+1) L (transfer a r k p * v) x =
      ((a+1 : ℕ) : ℝ) * ((-1 : ℝ)^a *
        x.val (X 0 ^ p * rename Fin.succ (delta a * (symG a r k).val) * v.val)) := by
  rw [theta_apply,Subalgebra.coe_mul,← mul_assoc,← transfer_identity,wedgeRow,
    sum_mul,map_sum]
  simp only [cofactor_test,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end FQHEResearch.LaughlinE05
