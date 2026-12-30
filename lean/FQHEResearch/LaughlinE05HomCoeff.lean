import FQHEResearch.LaughlinE05SymCoeff

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem three_hom (a k : ℕ) : (g a 3 k).IsHomogeneous k := by
  intro d hd
  change Finsupp.weight (1 : Fin a → ℕ) d = k
  rw [← sum_exponents]
  rw [coeff_three] at hd
  by_contra h
  rw [if_neg h] at hd
  exact hd rfl

theorem symMono_hom (u v : ℕ) : (symMono u v).IsHomogeneous (u+v) := by
  have he (u v : ℕ) : (monomial (exTwo u v) (1:ℝ)).IsHomogeneous (u+v) := by
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    change Finsupp.weight (1 : Fin 2 → ℕ) (exTwo u v) = _
    rw [← sum_exponents,Fin.sum_univ_two,exTwo_zero,exTwo_one]
  exact (he u v).add (by rw [add_comm u v]; exact he v u)

theorem sym_product_hom (u v k : ℕ) :
    (symMono u v * (delta 2 * g 2 3 k)).IsHomogeneous (k+1+u+v) := by
  have hd : (delta 2).IsHomogeneous 1 := by
    simpa using delta_homogeneous 2 1
  convert (symMono_hom u v).mul (hd.mul (three_hom 2 k)) using 1 <;> omega

end
end FQHEResearch.LaughlinE05
