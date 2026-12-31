import FQHEResearch.StaticD04AxisProjectionGram
import FQHEResearch.StaticD05SingleAxisContactContraction

/-! Cross projection of an already occupied vector is small in norm,
not just in one selected matrix element. The actual orthogonal
projection identity removes the extraneous norm factor. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

theorem axisOccupiedProject_cross_norm {u v : Axis s}
    (hu : dot u u=1) (hv : dot v v=1) {d n D : ℕ}
    {ρ : ℝ} (hρ : 0≤ρ) (hpair : |dot u v|≤ρ)
    (hd : d-n≤D) (hn : D≤n) {g : P s} (hg : g.IsHomogeneous d)
    (hfix : axisOccupiedProject v n g=g) :
    ‖axisOccupiedProject u n g‖≤eta ρ D n*‖g‖ := by
  have h := axisOccupiedProject_overlap hu hv hpair hd hn hg hg
  rw [hfix] at h
  let f := axisOccupiedProject u n g
  have he : ‖f‖^2=(⟪f,g⟫_ℂ).re := by
    change ‖f‖^2=(⟪axisOccupiedProject u n g,g⟫_ℂ).re
    rw [axisOccupiedProject_inner_self u hu n g]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) f
  have hsq : ‖f‖^2≤eta ρ D n*(‖f‖*‖g‖) := by
    rw [he]
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h
  change ‖f‖≤_
  by_cases hz : ‖f‖=0
  · rw [hz]
    exact mul_nonneg (eta_nonneg hρ) (norm_nonneg _)
  · have hp : 0<‖f‖ := lt_of_le_of_ne (norm_nonneg _) (fun h=>hz h.symm)
    apply le_of_mul_le_mul_left _ hp
    calc
      ‖f‖*‖f‖=‖f‖^2 := by ring
      _ ≤ eta ρ D n*(‖f‖*‖g‖) := hsq
      _ = ‖f‖*(eta ρ D n*‖g‖) := by ring

end
end FQHEResearch.StaticD04
