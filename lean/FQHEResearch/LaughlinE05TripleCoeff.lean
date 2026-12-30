import FQHEResearch.LaughlinE05SmallDelta

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem delta_three_sum : delta 3 =
    monomial (exThree 0 1 2) 1 - monomial (exThree 0 2 1) 1 -
    monomial (exThree 1 0 2) 1 + monomial (exThree 2 0 1) 1 +
    monomial (exThree 1 2 0) 1 - monomial (exThree 2 1 0) 1 := by
  rw [delta_three]
  simp only [monic_three,pow_zero,pow_one,one_mul,mul_one]
  ring

theorem coeff_exThree (d : Expo 3) (u v w k : ℕ)
    (hu : u ≤ 2) (hv : v ≤ 2) (hw : w ≤ 2) :
    coeff d (monomial (exThree u v w) 1 * g 3 3 k) =
      if d 0 + d 1 + d 2 = k + (u+v+w) then
        cThree (d 0) u * cThree (d 1) v * cThree (d 2) w else 0 := by
  have he0 : exThree u v w 0 = u := by simp [exThree]
  have he1 : exThree u v w 1 = v := by simp [exThree]
  have he2 : exThree u v w 2 = w := by simp [exThree]
  rw [shift_coeff]
  · simp only [Fin.sum_univ_three,Fin.prod_univ_three,he0,he1,he2]
  · intro i
    fin_cases i <;> simp [he0,he1,he2,hu,hv,hw]

theorem triple_coeff (d : Expo 3) (k : ℕ) :
    coeff d (delta 3 * g 3 3 k) =
      if d 0 + d 1 + d 2 = k+3 then
        (((d 1 : ℝ) - d 0) * ((d 2 : ℝ) - d 0) * ((d 2 : ℝ) - d 1)) / 2 else 0 := by
  rw [delta_three_sum]
  simp only [sub_mul,add_mul,coeff_sub,coeff_add]
  rw [coeff_exThree _ 0 1 2 _ (by decide) (by decide) (by decide),
    coeff_exThree _ 0 2 1 _ (by decide) (by decide) (by decide),
    coeff_exThree _ 1 0 2 _ (by decide) (by decide) (by decide),
    coeff_exThree _ 2 0 1 _ (by decide) (by decide) (by decide),
    coeff_exThree _ 1 2 0 _ (by decide) (by decide) (by decide),
    coeff_exThree _ 2 1 0 _ (by decide) (by decide) (by decide)]
  by_cases h : d 0 + d 1 + d 2 = k+3
  · simp only [show 0+1+2=3 from rfl,show 0+2+1=3 from rfl,
      show 1+0+2=3 from rfl,show 2+0+1=3 from rfl,
      show 1+2+0=3 from rfl,show 2+1+0=3 from rfl,if_pos h,cThree]
    norm_num
    ring
  · simp [h]

end
end FQHEResearch.LaughlinE05
