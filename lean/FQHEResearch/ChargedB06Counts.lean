import FQHEResearch.ChargedB06Window
import FQHEResearch.ChargedB06Seven
import FQHEResearch.ChargedB06Eight

/-! B.30 and B.31 at the physical fluxes. Spin is integral for
both shells, so use l rather than 2l in the interface below. -/

set_option maxRecDepth 5000

open Module
namespace FQHEResearch.ChargedB06
open JainA02PhysicalHilbert
open SingleHole (kernel)

variable {p N M : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

noncomputable abbrev seven (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) :=
  kernel 6 (p*6+2) p g g6

noncomputable abbrev eight (p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) :=
  kernel 7 (p*7+3) p g g6

noncomputable def multiplicity (U : Submodule ℂ (H N M)) (l : ℕ) :=
  finrank ℂ (peaks U ((N+1)*M/2-l))

variable (hp : 1 ≤ p) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hp hg hg6

theorem seven_spin (l : ℕ) (hl : l ≤ 2) :
    multiplicity (seven p g g6) l = finrank ℂ (sector 7 8 (28-l) p) := by
  unfold seven multiplicity
  rw [show p*6+2 = (p-1)*6+8 by omega,
    show 7*((p-1)*6+8)/2-l = shift 6 p+(28-l) by norm_num [shift,Nat.choose]; omega]
  exact peak_dimension (n:=1) (f:=8) hg hg6 (Or.inl rfl) hp (by omega) _

theorem eight_spin (l : ℕ) (hl : l ≤ 4) :
    multiplicity (eight p g g6) l = finrank ℂ (sector 8 10 (40-l) p) := by
  unfold eight multiplicity
  rw [show p*7+3 = (p-1)*7+10 by omega,
    show 8*((p-1)*7+10)/2-l = shift 7 p+(40-l) by norm_num [shift,Nat.choose]; omega]
  exact peak_dimension (n:=2) (f:=10) hg hg6 (Or.inr rfl) hp (by omega) _

theorem eight_above (l : ℕ) (hl : 4 < l) : multiplicity (eight p g g6) l = 0 := by
  unfold multiplicity eight
  rw [peak_zero hg hg6 hp (by decide) (by norm_num [shift,Nat.choose,lower]; omega),finrank_bot]

theorem seven_dimension : finrank ℂ (seven p g g6) = 10 := by
  have hw := window (seven p g g6) (kernel_invariant hg hg6) (shift 6 p+26) 2
    (by norm_num [shift,Nat.choose]; omega)
    (fun _ h => peak_zero hg hg6 hp (by decide) h)
  have he (i : ℕ) : finrank ℂ (peaks (seven p g g6) (shift 6 p+26+i)) =
      finrank ℂ (sector 7 8 (26+i) p) := by
    unfold seven
    rw [show p*6+2 = (p-1)*6+8 by omega,add_assoc (shift 6 p) 26 i]
    exact peak_dimension (n:=1) (f:=8) hg hg6 (Or.inl rfl) hp (by omega) _
  rw [hw]
  simp only [he,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  simpa using seven_count p hp

theorem eight_dimension : finrank ℂ (eight p g g6) = 60 := by
  have hw := window (eight p g g6) (kernel_invariant hg hg6) (shift 7 p+36) 4
    (by norm_num [shift,Nat.choose]; omega)
    (fun _ h => peak_zero hg hg6 hp (by decide) h)
  have he (i : ℕ) : finrank ℂ (peaks (eight p g g6) (shift 7 p+36+i)) =
      finrank ℂ (sector 8 10 (36+i) p) := by
    unfold eight
    rw [show p*7+3 = (p-1)*7+10 by omega,add_assoc (shift 7 p) 36 i]
    exact peak_dimension (n:=2) (f:=10) hg hg6 (Or.inr rfl) hp (by omega) _
  rw [hw]
  simp only [he,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  simpa using eight_count p hp

end FQHEResearch.ChargedB06
