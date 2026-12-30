import FQHEResearch.LaughlinE05MomentBridge

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem delta_two_sum : delta 2 = monomial (exTwo 0 1) 1 - monomial (exTwo 1 0) 1 := by
  rw [delta_two]
  simp [monic_two]

theorem pair_coeff (d : Expo 2) (k : ℕ) :
    coeff d (delta 2 * g 2 3 k) =
      if d 0 + d 1 = k+1 then
        (((d 1 : ℝ)-d 0) * ((d 0 : ℝ)+1) * ((d 1 : ℝ)+1)) / 2 else 0 := by
  have h0 : exTwo 0 1 0 ≤ 2 ∧ exTwo 0 1 1 ≤ 2 := by simp
  have h1 : exTwo 1 0 0 ≤ 2 ∧ exTwo 1 0 1 ≤ 2 := by simp
  have hs0 : ∀ i, exTwo 0 1 i ≤ 2 := by intro i; fin_cases i <;> simp
  have hs1 : ∀ i, exTwo 1 0 i ≤ 2 := by intro i; fin_cases i <;> simp
  rw [delta_two_sum,sub_mul,coeff_sub,shift_coeff d _ hs0,shift_coeff d _ hs1]
  simp only [Fin.sum_univ_two,Fin.prod_univ_two,exTwo_zero,exTwo_one]
  by_cases h : d 0 + d 1 = k+1
  · simp only [if_pos h,cThree]
    norm_num
    ring
  · simp [h]

end
end FQHEResearch.LaughlinE05
