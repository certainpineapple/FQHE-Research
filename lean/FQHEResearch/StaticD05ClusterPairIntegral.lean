import FQHEResearch.StaticD05ClusterPairSeries
import FQHEResearch.StaticD05ClusterMeasure

/-! The planar D.2 Gaussian integral of a cluster tensor splits
into the local pair-jet integral and the spectator Fischer mass. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD01 MvPolynomial MeasureTheory
noncomputable section

variable {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)

private theorem cluster_gaussian_left (i : Fin a) (u : Sample s) :
    gaussian (clusterLeft r i) u ∘ clusterLeft r = gaussian i (u ∘ clusterLeft r) := by
  funext k
  simp [gaussian,Function.comp_apply,(cluster_left_injective r).eq_iff]

private theorem cluster_gaussian_right (i : Fin a) (u : Sample s) :
    gaussian (clusterLeft r i) u ∘ clusterRight r =
      fun k => Four.sample ((u ∘ clusterRight r) k) := by
  funext k
  simp [gaussian,Four.sample,Function.comp_apply,(cluster_left_right_ne r i k).symm]

theorem cluster_pair_jet_integral {p : ℕ} (o : Order p)
    (i j : Fin a) (F : Wave a) (G : Wave b) (w : Pattern s) :
    (∫ u, ‖StaticD01.Plane.coeffAt o
        (series (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w
          (gaussian (clusterLeft r i) u))‖^2 ∂sphere s) =
      (∫ u, ‖StaticD01.Plane.coeffAt o
          (series i j F (w ∘ clusterLeft r) (gaussian i u))‖^2 ∂sphere a) *
        size (G (w ∘ clusterRight r)) := by
  have hp (u : Sample s) :
      ‖StaticD01.Plane.coeffAt o
        (series (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w
          (gaussian (clusterLeft r i) u))‖^2 =
      ‖StaticD01.Plane.coeffAt o
        (series i j F (w ∘ clusterLeft r) (gaussian i (u ∘ clusterLeft r)))‖^2 *
      ‖eval (fun k => Four.sample ((u ∘ clusterRight r) k)) (G (w ∘ clusterRight r))‖^2 := by
    rw [cluster_pair_coeff,cluster_gaussian_left,cluster_gaussian_right,norm_mul,mul_pow,mul_comm]
  simp_rw [hp]
  unfold size
  exact sphere_cluster_product r
    (fun u : Sample a => ‖StaticD01.Plane.coeffAt o
      (series i j F (w ∘ clusterLeft r) (gaussian i u))‖^2)
    (fun u : Sample b => ‖eval (fun k => Four.sample (u k)) (G (w ∘ clusterRight r))‖^2)

end
end FQHEResearch.StaticD05.Sector
