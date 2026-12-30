import FQHEResearch.LaughlinE05Weights

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
noncomputable section

variable {K : Type} [Field K]

def eraseVar (a : ℕ) : Coord K →ₐ[K] Coord K :=
  aeval (fun j => if j = a then 0 else X j)

@[simp] theorem eraseVar_X (a j : ℕ) :
    eraseVar (K := K) a (X j) = if j = a then 0 else X j := by
  simp [eraseVar]

theorem eraseVar_dvd (a : ℕ) (p : Coord K) : X a ∣ p - eraseVar a p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [eraseVar]
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,eraseVar_X]
    split
    · subst i
      rw [mul_zero,sub_zero]
      exact dvd_mul_left _ _
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem eraseVar_pure (a : ℕ) {p : Coord K} {n : ℤ} (hp : Pure n p) :
    Pure n (eraseVar a p) := by
  rw [p.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro e he
  have hem := hp (mem_support_iff.mp he)
  by_cases ha : a ∈ e.support
  · rw [monomial_eq, map_mul,Finsupp.prod,map_prod]
    have hz : eraseVar a ((X a : Coord K)^e a) = 0 := by
      rw [map_pow,eraseVar_X,if_pos rfl,zero_pow (Finsupp.mem_support_iff.mp ha)]
    rw [prod_eq_zero ha hz,mul_zero]
    exact pure_zero _
  · have hm : eraseVar a (monomial e (coeff e p)) = monomial e (coeff e p) := by
      rw [monomial_eq,map_mul,algHom_C,Finsupp.prod,map_prod]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [map_pow,eraseVar_X,if_neg (by rintro rfl; contradiction)]
    rw [hm]
    exact isWeightedHomogeneous_monomial _ _ _ hem

end
end FQHEResearch.LaughlinE05
