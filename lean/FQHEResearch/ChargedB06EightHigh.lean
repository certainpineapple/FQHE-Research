import FQHEResearch.ChargedB06ContactRank
import FQHEResearch.ChargedB06Readout
import FQHEResearch.ChargedB06D36

/-! The extremal block at N = 8. On the third and fourth columns of
the integral basis the contact matrix is lower triangular. Its diagonal
is 4p(7p+3), 8(3p+1)², so a cubic root test is unnecessary. -/

namespace FQHEResearch.ChargedB06

private def leftTail := orb 8 + orb 10
private def rightTail := orb 9 + orb 9

theorem eight_leading_minor (p : ℕ) :
    contact p (orb 8 + orb 10) (D36.data.solution 2) = 4*(p:ℂ)*(7*p+3) ∧
    contact p (orb 8 + orb 10) (D36.data.solution 3) = 0 ∧
    contact p (orb 9 + orb 9) (D36.data.solution 3) = 8*(3*(p:ℂ)+1)^2 := by
  have ha : samples D36.data 2 (orb 8 + orb 10) = (0,1,0,-2) := by decide +kernel
  have hb : samples D36.data 3 (orb 8 + orb 10) = (0,0,0,0) := by decide +kernel
  have hc : samples D36.data 3 (orb 9 + orb 9) = (0,0,0,8) := by decide +kernel
  rw [contact_entry p ha, contact_entry p hb, contact_entry p hc]
  norm_num [restored]
  constructor <;> ring

theorem eight_high (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (sector 8 10 36 p) = 2 := by
  have he : (pair leftTail rightTail).check (D36.data.N-6) D36.data.f (D36.data.D-18) 0 =
      true := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := eight_leading_minor p
  have hs : contact p (orb 8 + orb 10) (D36.data.solution 2) ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (seven_factor p hp).2) (seven_factor p hp).1
  have ht : contact p (orb 9 + orb 9) (D36.data.solution 3) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (by norm_num) (square_factor p)
  exact measured_count D36.verified he
    (two_surjective (D36.verified.solution_mem 2) (D36.verified.solution_mem 3) hs hb ht)

end FQHEResearch.ChargedB06
