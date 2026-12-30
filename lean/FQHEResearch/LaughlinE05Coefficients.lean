import FQHEResearch.LaughlinE05Binomial

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

variable {a : ℕ}

theorem prod_monic (e : Expo a) (c : Fin a → ℝ) :
    (∏ i, C (c i) * X i ^ e i) = monomial e (∏ i, c i) := by
  rw [prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]

theorem coeff_three (d : Expo a) (k : ℕ) :
    coeff d (g a 3 k) =
      if (∑ i, d i) = k then ∏ i, (((2+d i).choose 2 : ℕ) : ℝ) else 0 := by
  classical
  rw [g_three]
  simp only [prod_monic, coeff_sum, coeff_monomial]
  by_cases hk : (∑ i, d i) = k
  · have hd : d ∈ (univ : Finset (Fin a)).finsuppAntidiag k := by
      rw [mem_finsuppAntidiag]
      exact ⟨hk,subset_univ _⟩
    rw [if_pos hk, sum_eq_single_of_mem d hd]
    · simp
    · intro b _ hb
      simp [hb]
  · rw [if_neg hk]
    apply sum_eq_zero
    intro e he
    have hn : e ≠ d := by
      intro h
      subst e
      exact hk (mem_finsuppAntidiag.mp he).1
    simp [hn]

end
end FQHEResearch.LaughlinE05
