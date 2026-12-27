import FQHEResearch.JainA05SingleLiftRows
import FQHEResearch.JainA06PairDegree

/-! The five rows with f=1 have total degree 10p+2. Removing the
common Vandermonde and then the forced factors of the one-pair
restriction leaves a scalar, possibly zero at this stage. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02FiveShiftFactors
open JainA05FiveChart JainA05LocalRows JainA05RankStability.Exterior
open JainA06

variable {p : ℕ}

theorem D_grade (p j : ℕ) : RowGrade (D p (Polynomial.X^j)) j := by
  obtain ⟨ha,hb⟩ := ordinary_grade (true,j)
  refine ⟨?_,hb⟩
  intro k hk
  apply ha
  change (Polynomial.derivative (Polynomial.X^j : Polynomial ℂ)).coeff k ≠ 0
  intro he
  simp [D,Polynomial.coeff_C_mul, he] at hk

theorem row_grade (p : ℕ) (i : Fin 5) : RowGrade (rows p 1 i) (![1,0,1,2,3] i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change RowGrade (E 1) 1
    simp [RowGrade,E,Polynomial.coeff_one]
  · have h : ![1,0,1,2,3] j.succ = j.val := by fin_cases j <;> rfl
    rw [h]
    exact D_grade p j.val

theorem lift_grade (p : ℕ) : IsHomogeneous (lift p 1) (10*p+2) := by
  intro d hd
  have H := localDet_coeff_grade p _ _ (row_grade p) d hd
  have hs : (∑ i : Fin 5, ![1,0,1,2,3] i) = 7 := by simp [Fin.sum_univ_succ]
  rw [hs, show Nat.choose (4+1) 2 = 10 by decide,Nat.mul_comm p 10] at H
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  rw [degree_eq_sum]
  omega

theorem constant_restriction (hp : 1 ≤ p) :
    ∃ (Q : P 4) (a : ℂ), lift p 1 = Delta 4^(p-1)*Q ∧
      rename single Q = Eq14GroupedFactor 1 3 * C a := by
  obtain ⟨Q,hQ,hs,hz⟩ := lift_residual hp 1
  by_cases hn : rename single Q = 0
  · exact ⟨Q,0,hQ,by rw [hn,map_zero,mul_zero]⟩
  obtain ⟨T,hT,_⟩ := single_factorization hs hz
  have hne : Q ≠ 0 := by intro he; simp [he] at hn
  have hgr := lift_grade p
  rw [hQ] at hgr
  obtain ⟨m,hm,hQm⟩ := homogeneous_division hgr
    (mul_ne_zero (pow_ne_zero _ (Delta_ne 4)) hne) (Delta_grade 4 _)
  have hg : IsHomogeneous (Eq14GroupedFactor 1 3 * T) m := hT ▸ hQm.rename_isHomogeneous
  obtain ⟨k,hk,ht⟩ := homogeneous_division hg (hT ▸ hn) (pair_grade 1 3)
  have h₀ : k = 0 := by
    rw [show Nat.choose (4+1) 2 = 10 by decide] at hm
    rw [show pairDegree 1 3 = 12 by decide] at hk
    omega
  subst k
  obtain ⟨a,ha⟩ := homogeneous_constant ht
  exact ⟨Q,a,hQ,by rw [hT,ha]⟩

end FQHEResearch.JainA05SingleLift
