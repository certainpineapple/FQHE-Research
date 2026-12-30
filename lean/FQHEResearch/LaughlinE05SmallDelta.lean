import FQHEResearch.LaughlinE05ShiftCoeff

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem delta_two : delta 2 = (X 1 - X 0 : P 2) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  simp [delta,deltaAt,Fin.prod_univ_two,h0,h1]

theorem delta_three : delta 3 = (X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1) := by
  have h0 : (Ioi (0 : Fin 3)) = {1,2} := by decide
  have h1 : (Ioi (1 : Fin 3)) = {2} := by decide
  have h2 : (Ioi (2 : Fin 3)) = ∅ := by decide
  simp [delta,deltaAt,Fin.prod_univ_three,h0,h1,h2]

def exThree (u v w : ℕ) : Expo 3 :=
  Finsupp.single 0 u + Finsupp.single 1 v + Finsupp.single 2 w

theorem monic_three (u v w : ℕ) :
    monomial (exThree u v w) (1 : ℝ) = X 0 ^ u * X 1 ^ v * X 2 ^ w := by
  simp [exThree,monomial_add_single,← X_pow_eq_monomial]

end
end FQHEResearch.LaughlinE05
