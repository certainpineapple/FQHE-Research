import FQHEResearch.ChargedB07D6
import FQHEResearch.ChargedB07D7
import FQHEResearch.ChargedB07D8
import FQHEResearch.ChargedB07D18
import FQHEResearch.ChargedB07D19
import FQHEResearch.ChargedB07D20
import FQHEResearch.ChargedB07D21
import FQHEResearch.ChargedB06ContactRank
import FQHEResearch.ChargedB06Readout

/-! Paper III, B.29–30. Four particles have no six-particle test.
At six particles the unique nonempty spectator list consists of the
empty monomial, and only at spin three. -/

namespace FQHEResearch.TwoHoles
open ChargedB06

theorem four_multiplicities :
    Module.finrank ℂ (highest 4 4 6) = 2 ∧
    Module.finrank ℂ (highest 4 4 7) = 0 ∧
    Module.finrank ℂ (highest 4 4 8) = 1 :=
  ⟨D6.verified.dimension, D7.verified.dimension, D8.verified.dimension⟩

theorem four_count :
    5 * Module.finrank ℂ (highest 4 4 6) +
    3 * Module.finrank ℂ (highest 4 4 7) +
        Module.finrank ℂ (highest 4 4 8) = 11 := by
  obtain ⟨a,b,c⟩ := four_multiplicities
  rw [a,b,c]

theorem six_before :
    Module.finrank ℂ (highest 6 7 18) = 3 ∧
    Module.finrank ℂ (highest 6 7 19) = 1 ∧
    Module.finrank ℂ (highest 6 7 20) = 3 ∧
    Module.finrank ℂ (highest 6 7 21) = 0 :=
  ⟨D18.verified.dimension, D19.verified.dimension, D20.verified.dimension,
    D21.verified.dimension⟩

theorem six_contact (p : ℕ) :
    contact p 0 (D18.data.solution 2) = -4 * (3*(p:ℂ)+1)^2 := by
  have hs : samples D18.data 2 0 = (0,0,0,-4) := by decide +kernel
  rw [contact_entry p hs]
  norm_num [restored]
  ring

theorem six_high (p : ℕ) : Module.finrank ℂ (sector 6 7 18 p) = 2 := by
  have he : (single 0).check (D18.data.N-6) D18.data.f (D18.data.D-18) 0 =
      true := by decide +kernel
  have hn : contact p 0 (D18.data.solution 2) ≠ 0 := by
    rw [six_contact]
    exact mul_ne_zero (by norm_num) (square_factor p)
  exact measured_count D18.verified he
    (one_surjective (D18.verified.solution_mem 2) hn)

theorem six_multiplicities (p : ℕ) :
    Module.finrank ℂ (sector 6 7 18 p) = 2 ∧
    Module.finrank ℂ (sector 6 7 19 p) = 1 ∧
    Module.finrank ℂ (sector 6 7 20 p) = 3 ∧
    Module.finrank ℂ (sector 6 7 21 p) = 0 := by
  refine ⟨six_high p, ?_, ?_, ?_⟩
  · rw [no_spectators p (by decide +kernel)]
    exact six_before.2.1
  · rw [no_spectators p (by decide +kernel)]
    exact six_before.2.2.1
  · rw [no_spectators p (by decide +kernel)]
    exact six_before.2.2.2

theorem six_count (p : ℕ) :
    7 * Module.finrank ℂ (sector 6 7 18 p) +
    5 * Module.finrank ℂ (sector 6 7 19 p) +
    3 * Module.finrank ℂ (sector 6 7 20 p) +
        Module.finrank ℂ (sector 6 7 21 p) = 28 := by
  obtain ⟨a,b,c,d⟩ := six_multiplicities p
  rw [a,b,c,d]

end FQHEResearch.TwoHoles
