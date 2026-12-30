import FQHEResearch.ChargedB06ContactRank
import FQHEResearch.ChargedB06Readout
import FQHEResearch.ChargedB06D37
import FQHEResearch.ChargedB06D38

/-! A single available spectator monomial in each of the spin 3 and
spin 2 blocks. The contact has rank one at every positive integer p. -/

namespace FQHEResearch.ChargedB06

theorem eight_middle_entries (p : ℕ) :
    contact p (orb 9 + orb 10) (D37.data.solution 1) = 8*(p:ℂ)*(7*p+3) ∧
    contact p (orb 10 + orb 10) (D38.data.solution 5) = 24*(3*(p:ℂ)+1)^2 := by
  have ha : samples D37.data 1 (orb 9 + orb 10) = (0,2,0,-4) := by decide +kernel
  have hb : samples D38.data 5 (orb 10 + orb 10) = (0,0,0,24) := by decide +kernel
  rw [contact_entry p ha, contact_entry p hb]
  constructor <;> norm_num [restored] <;> ring

theorem eight_three (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (sector 8 10 37 p) = 1 := by
  have he : (single (orb 9 + orb 10)).check (D37.data.N-6) D37.data.f (D37.data.D-18) 0 =
      true := by decide +kernel
  have hn : contact p (orb 9 + orb 10) (D37.data.solution 1) ≠ 0 := by
    rw [(eight_middle_entries p).1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (seven_factor p hp).2) (seven_factor p hp).1
  exact measured_count D37.verified he (one_surjective (D37.verified.solution_mem 1) hn)

theorem eight_two (p : ℕ) :
    Module.finrank ℂ (sector 8 10 38 p) = 5 := by
  have he : (single (orb 10 + orb 10)).check (D38.data.N-6) D38.data.f (D38.data.D-18) 0 =
      true := by decide +kernel
  have hn : contact p (orb 10 + orb 10) (D38.data.solution 5) ≠ 0 := by
    rw [(eight_middle_entries p).2]
    exact mul_ne_zero (by norm_num) (square_factor p)
  exact measured_count D38.verified he (one_surjective (D38.verified.solution_mem 5) hn)

end FQHEResearch.ChargedB06
