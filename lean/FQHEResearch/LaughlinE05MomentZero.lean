import FQHEResearch.LaughlinE05Moments

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem exTwo_eta (d : Expo 2) : exTwo (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

theorem monic_two (u v : ℕ) :
    monomial (exTwo u v) (1 : ℝ) = X 0 ^ u * X 1 ^ v := by
  simp [exTwo,monomial_add_single,← X_pow_eq_monomial]

theorem delta_power_monic (u v : ℕ) :
    delta 2 ^ 5 * monomial (exTwo u v) 1 =
      monomial (exTwo u (v+5)) 1 - (5:ℝ) • monomial (exTwo (u+1) (v+4)) 1 +
      (10:ℝ) • monomial (exTwo (u+2) (v+3)) 1 -
      (10:ℝ) • monomial (exTwo (u+3) (v+2)) 1 +
      (5:ℝ) • monomial (exTwo (u+4) (v+1)) 1 -
      monomial (exTwo (u+5) v) 1 := by
  rw [delta_two]
  simp only [monic_two,smul_eq_C_mul,map_ofNat,pow_add,pow_one]
  ring

theorem moment_delta_monic (K s u v : ℕ) (hs : s = 1 ∨ s = 3) :
    momentTwo K s (delta 2 ^ 5 * monomial (exTwo u v) 1) = 0 := by
  rw [delta_power_monic]
  simp only [map_sub,map_add,map_smul,moment_monic,smul_eq_mul]
  by_cases h : u+v+5 = K
  · have h0 : u + (v+5) = K := by omega
    have h1 : u+1 + (v+4) = K := by omega
    have h2 : u+2 + (v+3) = K := by omega
    have h3 : u+3 + (v+2) = K := by omega
    have h4 : u+4 + (v+1) = K := by omega
    have h5 : u+5 + v = K := by omega
    simp only [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos h4,if_pos h5]
    rcases hs with rfl | rfl <;> push_cast <;> ring
  · have h0 : u + (v+5) ≠ K := by omega
    have h1 : u+1 + (v+4) ≠ K := by omega
    have h2 : u+2 + (v+3) ≠ K := by omega
    have h3 : u+3 + (v+2) ≠ K := by omega
    have h4 : u+4 + (v+1) ≠ K := by omega
    have h5 : u+5 + v ≠ K := by omega
    simp [h0,h1,h2,h3,h4,h5]

theorem moment_delta (K s : ℕ) (hs : s = 1 ∨ s = 3) (q : P 2) :
    momentTwo K s (delta 2 ^ 5 * q) = 0 := by
  classical
  rw [as_sum q,mul_sum,map_sum]
  apply sum_eq_zero
  intro d _
  rw [show monomial d (coeff d q) = (coeff d q) • monomial d 1 by
    rw [smul_monomial,smul_eq_mul,mul_one],mul_smul_comm,map_smul]
  rw [← exTwo_eta d,moment_delta_monic K s _ _ hs,smul_zero]

end
end FQHEResearch.LaughlinE05
