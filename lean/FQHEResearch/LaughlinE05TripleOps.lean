import FQHEResearch.LaughlinE05BoxEval

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def vandThree (d : Expo 3) : ℝ :=
  ((d 1:ℝ)-d 0) * ((d 2:ℝ)-d 0) * ((d 2:ℝ)-d 1)

/-- The labelled orbital sum is divided by 3! to count each Slater
occupation once. The index f records complementary orbital indices. -/
def tripleOp (L K : ℕ) : Module.Dual ℝ (State 3 L) :=
  (-1/6:ℝ) • ∑ f : Fin 3 → Fin (L+1),
    if (∑ i, tupleExp f i) + K = 3*L then
      vandThree (tupleExp f) • test (monomial (tupleExp f) 1) else 0

theorem theta_triple (L k K : ℕ) (h : k+3+K=3*L) (x : State 3 L) :
    theta 3 L (symG 3 3 k) x = -3 * tripleOp L K x := by
  classical
  rw [theta_apply]
  change x.val (delta 3 * incl 3 (symG 3 3 k)) = _
  rw [incl_symG,boxEval_apply]
  simp only [tripleOp,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    ite_apply,LinearMap.zero_apply]
  simp only [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [triple_coeff]
  by_cases hf : (∑ i, tupleExp f i) + K = 3*L
  · have he : tupleExp f 0 + tupleExp f 1 + tupleExp f 2 = k+3 := by
      rw [Fin.sum_univ_three] at hf
      omega
    rw [if_pos he,if_pos hf,LinearMap.smul_apply,test_apply]
    unfold vandThree
    simp only [smul_eq_mul]
    ring
  · have he : tupleExp f 0 + tupleExp f 1 + tupleExp f 2 ≠ k+3 := by
      intro he
      apply hf
      rw [Fin.sum_univ_three]
      omega
    rw [if_neg he,if_neg hf]
    simp

end
end FQHEResearch.LaughlinE05
