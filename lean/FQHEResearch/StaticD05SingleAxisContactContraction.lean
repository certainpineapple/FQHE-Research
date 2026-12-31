import FQHEResearch.StaticD05AxisOccupiedContactRow

/-! Single physical occupation projection is a true contraction,
including every internal contact. No homogeneous-degree bound or
separation estimate is needed for this one-axis inequality. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

theorem axisOccupiedProject_norm_le (v : Axis s) (hv : dot v v=1) (n : ℕ) (f : P s) :
    ‖axisOccupiedProject v n f‖ ≤ ‖f‖ := by
  let g := axisOccupiedProject v n f
  have he := axisOccupiedProject_inner_self v hv n f
  have h : ‖g‖^2 ≤ ‖g‖*‖f‖ := by
    calc
      _ = (⟪g,g⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) g
      _ = (⟪g,f⟫_ℂ).re := congrArg Complex.re he.symm
      _ ≤ ‖⟪g,f⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ _ := norm_inner_le_norm _ _
  change ‖g‖ ≤ ‖f‖
  by_cases hz : ‖g‖=0
  · rw [hz]
    exact norm_nonneg _
  · have hp : 0<‖g‖ := lt_of_le_of_ne (norm_nonneg _) (fun e=>hz e.symm)
    apply le_of_mul_le_mul_left _ hp
    simpa only [pow_two] using h

theorem axisOccupiedProject_zero (v : Axis s) (f : P s) :
    axisOccupiedProject v 0 f=axisVacuum v f := by
  simp [axisOccupiedProject,axisOccupiedTail]

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem occupied_internal_contact_le {p : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i≠j) {v : Axis s}
    (hu : dot v v=1) (hv : v i=v j) (n : ℕ) (F : Wave s) :
    contact i j p (occupiedWave v n F)≤contact i j p F := by
  simp only [contact_weighted_mass hp hne,Four.mass]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← occupied_weighted_pair_row hne hu hv]
  exact pow_le_pow_left₀ (norm_nonneg _) (axisOccupiedProject_norm_le
    _ ((pair_axis_image_dot hne v).trans hu) n _) 2

end
end FQHEResearch.StaticD05
