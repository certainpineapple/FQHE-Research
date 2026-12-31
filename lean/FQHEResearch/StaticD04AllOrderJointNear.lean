import FQHEResearch.StaticD04AllOrderJointMinNear

import FQHEResearch.StaticD04FiniteRowsNear

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

theorem actual_joint_all_north_near (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : actualJointSpace p r,
      ‖F.val.val (fun _=>false)-jointLocalInput p r‖<δ →
      trimer p (3*(p-1)) (normalizedTriple (p-1))-ε<jointNorthEnergy p r F.val.val := by
  have H := finite_rows_near_submodule (actualJointSpace p r) (jointLowest p r) (northAllRow p r) (jointLocalInput p r)
    (joint_lowest_reference_range p r) hε
    (m:=trimer p (3*(p-1)) (normalizedTriple (p-1)))
    (fun y hy=>by
      rw [← north_all_row_mass]
      exact joint_actual_all_north_lower hy)
  obtain ⟨δ,hδ,h⟩:=H
  refine ⟨δ,hδ,fun F hF=>?_⟩
  rw [north_all_row_mass]
  exact h F hF

end
end FQHEResearch.StaticD05
