import FQHEResearch.StaticD05ClusterTensorLift
import FQHEResearch.StaticD05GaussianFive
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Product Gaussian measure splits exactly along a disjoint labelled
partition, with no assumption on the polynomial degrees. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD01 StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def clusterJoin (r : Fin a ⊕ Fin b ≃ Fin s) :
    Sample a × Sample b ≃ᵐ Sample s :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Axis × Axis)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin s => Axis × Axis) r)

theorem cluster_join_measure (r : Fin a ⊕ Fin b ≃ Fin s) :
    MeasurePreserving (clusterJoin r) ((sphere a).prod (sphere b)) (sphere s) := by
  unfold clusterJoin sphere
  exact (measurePreserving_piCongrLeft (fun _ : Fin s => uniform.prod uniform) r).comp
    (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin a ⊕ Fin b => uniform.prod uniform))

theorem cluster_join_left (r : Fin a ⊕ Fin b ≃ Fin s) (x : Sample a × Sample b) :
    clusterJoin r x ∘ clusterLeft r = x.1 := by
  funext i
  change ((MeasurableEquiv.piCongrLeft (fun _ : Fin s => Axis × Axis) r)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Axis × Axis)).symm x))
      (r (Sum.inl i)) = x.1 i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem cluster_join_right (r : Fin a ⊕ Fin b ≃ Fin s) (x : Sample a × Sample b) :
    clusterJoin r x ∘ clusterRight r = x.2 := by
  funext i
  change ((MeasurableEquiv.piCongrLeft (fun _ : Fin s => Axis × Axis) r)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Axis × Axis)).symm x))
      (r (Sum.inr i)) = x.2 i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem sphere_cluster_product (r : Fin a ⊕ Fin b ≃ Fin s)
    (f : Sample a → ℝ) (g : Sample b → ℝ) :
    (∫ u, f (u ∘ clusterLeft r)*g (u ∘ clusterRight r) ∂sphere s) =
      (∫ u, f u ∂sphere a)*(∫ u, g u ∂sphere b) := by
  calc
    _ = ∫ x, f (clusterJoin r x ∘ clusterLeft r)*
        g (clusterJoin r x ∘ clusterRight r) ∂((sphere a).prod (sphere b)) :=
      ((cluster_join_measure r).integral_comp' _).symm
    _ = ∫ x, f x.1*g x.2 ∂((sphere a).prod (sphere b)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change f (clusterJoin r x ∘ clusterLeft r)*g (clusterJoin r x ∘ clusterRight r)=f x.1*g x.2
        rw [cluster_join_left,cluster_join_right])
    _ = _ := integral_prod_mul f g

end
end FQHEResearch.StaticD05.Sector
