import FQHEResearch.StaticD03Gram
import FQHEResearch.StaticD03TKFactors

/-! The checked TK contact is positive definite on the degree-three triple,
and positive semidefinite on the degree-one pair. -/

namespace FQHEResearch.StaticD03.TK
noncomputable section

def northMass (i : Fin 19) : ℝ := g i
def southMass (j : Fin 6) : ℝ := h j

theorem northMass_pos (i : Fin 19) : 0 < northMass i := Int.cast_pos.mpr (g_pos i)
theorem southMass_pos (i : Fin 6) : 0 < southMass i := Int.cast_pos.mpr (h_pos i)

theorem north_coercive (x : Fin 19 → ℝ) : ∑ i, (x i) ^ 2 ≤ quad north x := by
  simpa using north_factor.lower dA_pos wA_pos x

theorem north_strict : Strict (quad north) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  exact lt_of_lt_of_le (Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩) (north_coercive x)

theorem north_form : Form (quad north) := quad_form fun x =>
  le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (north_coercive x)

theorem south_form : Form (quad south) := by
  apply quad_form
  intro x
  simpa using south_factor.lower (by decide) wB_pos x

def combined := joint (quad north) (quad south) northMass southMass

theorem combined_form : Form combined :=
  joint_form north_form south_form northMass_pos southMass_pos

theorem combined_strict : Strict combined :=
  joint_strict north_form north_strict south_form northMass_pos southMass_pos

end
end FQHEResearch.StaticD03.TK