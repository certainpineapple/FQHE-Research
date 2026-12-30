import FQHEResearch.ChargedB06ContactRank
import FQHEResearch.ChargedB06Readout
import FQHEResearch.ChargedB06D26
import FQHEResearch.ChargedB06D27
import FQHEResearch.ChargedB06D28

/-! B.30, the exceptional seven-particle row. The only nonempty
spectator sector is the extremal weight, with exponent eight. -/

namespace FQHEResearch.ChargedB06

theorem seven_before :
    Module.finrank ℂ (highest 7 8 26) = 2 ∧
    Module.finrank ℂ (highest 7 8 27) = 1 ∧
    Module.finrank ℂ (highest 7 8 28) = 2 :=
  ⟨D26.verified.dimension, D27.verified.dimension, D28.verified.dimension⟩

theorem seven_contact (p : ℕ) :
    contact p (orb 8) (D26.data.solution 1) = 4*(p:ℂ)*(7*p+3) := by
  have hh : samples D26.data 1 (orb 8) = (0,1,0,-2) := by decide +kernel
  rw [contact_entry p hh]
  norm_num [restored]
  ring

theorem seven_high (p : ℕ) (hp : 1 ≤ p) : Module.finrank ℂ (sector 7 8 26 p) = 1 := by
  have he : (single (orb 8)).check (D26.data.N-6) D26.data.f (D26.data.D-18) 0 =
      true := by decide +kernel
  have hn : contact p (orb 8) (D26.data.solution 1) ≠ 0 := by
    rw [seven_contact]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (seven_factor p hp).2) (seven_factor p hp).1
  exact measured_count D26.verified he
    (one_surjective (D26.verified.solution_mem 1) hn)

theorem seven_multiplicities (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (sector 7 8 26 p) = 1 ∧
    Module.finrank ℂ (sector 7 8 27 p) = 1 ∧
    Module.finrank ℂ (sector 7 8 28 p) = 2 := by
  refine ⟨seven_high p hp, ?_, ?_⟩
  · rw [no_spectators p (by decide +kernel)]
    exact seven_before.2.1
  · rw [no_spectators p (by decide +kernel)]
    exact seven_before.2.2

theorem seven_count (p : ℕ) (hp : 1 ≤ p) :
    5 * Module.finrank ℂ (sector 7 8 26 p) + 3 * Module.finrank ℂ (sector 7 8 27 p) +
      Module.finrank ℂ (sector 7 8 28 p) = 10 := by
  obtain ⟨h,h',h''⟩ := seven_multiplicities p hp
  rw [h,h',h'']

end FQHEResearch.ChargedB06
