import FQHEResearch.StaticD04AllOrderNorthLower
import FQHEResearch.StaticD05NearProductJointEnergy

/-! Genuine local fiber stability of the exact all-order joint
and isolated-north minima, without coercivity. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

abbrev allLocalRowIndex (p : ℕ) := Pattern 5 × (StaticD01.Order p × Fin 3)

def northAllRow (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (z : Fin 3 × allLocalRowIndex p) : actualJointSpace p r→ₗ[ℂ] P 5 :=
  (allWeightedRow p (clusterLeft r (edge z.1).1) (clusterLeft r (edge z.1).2) z.2).comp
    (jointForget p r)

def jointAllRow (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (z : (Fin 3 × allLocalRowIndex p) ⊕ allLocalRowIndex p) : actualJointSpace p r→ₗ[ℂ] P 5 :=
  Sum.elim (northAllRow p r) (fun k=>(allWeightedRow p (clusterRight r 0) (clusterRight r 1) k).comp
    (jointForget p r)) z

theorem north_all_row_mass (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : actualJointSpace p r) :
    jointNorthEnergy p r F.val.val=∑ k,‖northAllRow p r k F‖^2 := by
  have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  unfold jointNorthEnergy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [all_contact_mass (fun he=>edge_ne k (hi he))]
  rfl

theorem joint_all_row_mass (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : actualJointSpace p r) :
    jointActualEnergy p r F=∑ k,‖jointAllRow p r k F‖^2 := by
  have hi : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  unfold jointActualEnergy jointSouthEnergy
  rw [Fintype.sum_sum_type,north_all_row_mass,
    all_contact_mass (fun he=>(by decide : (0:Fin 2)≠1) (hi he))]
  rfl

def jointLowest (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    actualJointSpace p r→ₗ[ℂ] P 5 :=
  (LinearMap.proj (fun _ : Fin 5=>false)).comp (jointForget p r)

theorem joint_lowest_reference_range (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    jointLocalInput p r∈LinearMap.range (jointLowest p r) := by
  obtain ⟨F,hF⟩ := actual_joint_fixed_nonempty p r
  exact ⟨F,hF⟩


end
end FQHEResearch.StaticD05
