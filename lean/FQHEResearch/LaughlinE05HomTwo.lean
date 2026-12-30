import FQHEResearch.LaughlinE05Boundary

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem exTwo_sum (d : Expo 2) : (∑ i, d i) = d 0 + d 1 := Fin.sum_univ_two _

theorem expand_two (p : P 2) {n : ℕ} (hp : p.IsHomogeneous n) :
    p = ∑ j ∈ range (n+1), monomial (exTwo (n-j) j) (coeff (exTwo (n-j) j) p) := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : d 0 + d 1 = n
  · rw [sum_eq_single (d 1)]
    · rw [if_pos]
      · rw [show exTwo (n-d 1) (d 1) = d by rw [show n-d 1=d 0 by omega,exTwo_eta]]
      rw [show n-d 1=d 0 by omega,exTwo_eta]
    · intro j _ hj
      rw [if_neg]
      intro he
      have := (exTwo_eq _ _ _ _).mp (he.trans (exTwo_eta d).symm)
      omega
    · simp [show d 1 < n+1 by omega]
  · have hz : coeff d p = 0 := hp.coeff_eq_zero (by
      have hd : d.degree = d 0 + d 1 := by
        rw [Finsupp.degree_eq_weight_one]
        change Finsupp.weight (1 : Fin 2 → ℕ) d = _
        rw [← sum_exponents, Fin.sum_univ_two]
      rwa [hd])
    rw [hz]
    symm
    apply sum_eq_zero
    intro j hj
    rw [if_neg]
    intro he
    have ht := (exTwo_eq _ _ _ _).mp (he.trans (exTwo_eta d).symm)
    have := mem_range.mp hj
    omega

theorem state_expand_two (x : State 2 L) (p : P 2) {n : ℕ} (hp : p.IsHomogeneous n) :
    x.val p = ∑ j ∈ range (n+1), coeff (exTwo (n-j) j) p *
      x.val (monomial (exTwo (n-j) j) 1) := by
  classical
  conv_lhs => rw [expand_two p hp]
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [show monomial _ (coeff _ p) = (coeff (exTwo (n-j) j) p) •
      monomial (exTwo (n-j) j) 1 by rw [smul_monomial,smul_eq_mul,mul_one],map_smul]
  rfl

end
end FQHEResearch.LaughlinE05
