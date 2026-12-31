import FQHEResearch.StaticD04AllOrderJointRows

import FQHEResearch.StaticD04FiniteRowsNear

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

theorem actual_joint_all_near_minimum (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ F : actualJointSpace p r,
      ‖F.val.val (fun _=>false)-jointLocalInput p r‖<δ →
      minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-ε <
        jointActualEnergy p r F := by
  have hn (F : actualJointSpace p r) : 0≤jointActualEnergy p r F := by
    rw [joint_all_row_mass]
    positivity
  have H := finite_rows_near_submodule (actualJointSpace p r) (jointLowest p r) (jointAllRow p r) (jointLocalInput p r)
    (joint_lowest_reference_range p r) hε
    (m:=minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)))
    (fun y hy=>by
      rw [← joint_all_row_mass]
      exact minimum_le (fun z _=>hn z) hy)
  obtain ⟨δ,hδ,h⟩:=H
  refine ⟨δ,hδ,fun F hF=>?_⟩
  rw [joint_all_row_mass]
  exact h F hF

end
end FQHEResearch.StaticD05
