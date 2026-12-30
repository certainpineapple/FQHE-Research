import FQHEResearch.LaughlinE05Density

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset PowerSeries
noncomputable section

variable {a : ℕ}

theorem g_three (a k : ℕ) :
    g a 3 k = ∑ e ∈ (Finset.univ : Finset (Fin a)).finsuppAntidiag k,
      ∏ i, (C (((2+e i).choose 2 : ℕ) : ℝ) * X i ^ e i) := by
  classical
  unfold g FQHEResearch.LaughlinE04.complete
  rw [PowerSeries.coeff_prod]
  apply sum_congr rfl
  intro e _
  apply prod_congr rfl
  intro i _
  rw [show 3=2+1 from rfl, FQHEResearch.LaughlinE05.coeff_back_pow]
  simp only [map_natCast,mul_comm]

end
end FQHEResearch.LaughlinE05
