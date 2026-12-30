import FQHEResearch.LaughlinE05HomCoeff

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def symFactor (n u v : ℕ) : ℝ := (((n:ℝ)-u-v+2)^2 - 3*((u:ℝ)-v)^2)

theorem eval_sym (x : State 2 L) (u v k : ℕ) (hk : L ≤ k+2) :
    x.val (symMono u v * (delta 2 * g 2 3 k)) =
      (symFactor (k+1+u+v) u v * stateMoment x (k+1+u+v) 1 -
        stateMoment x (k+1+u+v) 3) / 4 := by
  classical
  let n := k+1+u+v
  change _ = (symFactor n u v * stateMoment x n 1 - stateMoment x n 3) / 4
  rw [state_expand_two x _ (sym_product_hom u v k)]
  change (∑ j ∈ range (n+1), _) = _
  unfold stateMoment
  rw [mul_sum,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have := mem_range.mp hj; omega
  by_cases h : n-j ≤ L ∧ j ≤ L
  · rw [sym_pair_coeff L _ _ _ _ _ h.1 h.2 hk]
    have he : n-j+j = k+1+u+v := by dsimp [n] at *; omega
    rw [if_pos he]
    unfold symFactor
    rw [Nat.cast_sub hj']
    simp only [pow_one]
    ring
  · have hz := state_out x (n-j) j (by omega)
    rw [hz]
    ring

end
end FQHEResearch.LaughlinE05
