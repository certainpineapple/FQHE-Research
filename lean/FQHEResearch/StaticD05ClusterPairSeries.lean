import FQHEResearch.StaticD05ClusterPairAction

/-! Factorization of the actual pair series for a tensor-product
cluster lift across disjoint labels. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)
variable (i j : Fin a) (F : Wave a) (G : Wave b) (w : Pattern s)

private theorem cluster_get_factor (u v : Bool) :
    clusterTensorLift r F G (setPair (clusterLeft r i) (clusterLeft r j) w u v) =
      rename (clusterLeft r) (F (setPair i j (w ∘ clusterLeft r) u v)) *
      rename (clusterRight r) (G (w ∘ clusterRight r)) := by
  rw [clusterTensorLift,cluster_pair_pattern_left,cluster_pair_pattern_right]

private theorem cluster_regular_factor :
    regular (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w =
      rename (clusterLeft r) (regular i j F (w ∘ clusterLeft r)) *
        rename (clusterRight r) (G (w ∘ clusterRight r)) := by
  simp only [regular,cluster_get_factor,cluster_left_deriv_product,map_sub,map_add]
  ring

private theorem cluster_leftbar_factor :
    leftBar (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w =
      rename (clusterLeft r) (leftBar i j F (w ∘ clusterLeft r)) *
        rename (clusterRight r) (G (w ∘ clusterRight r)) := by
  simp only [leftBar,cluster_get_factor,cluster_left_deriv_product,map_sub]
  ring

private theorem cluster_rightbar_factor :
    rightBar (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w =
      rename (clusterLeft r) (rightBar i j F (w ∘ clusterLeft r)) *
        rename (clusterRight r) (G (w ∘ clusterRight r)) := by
  simp only [rightBar,cluster_get_factor,cluster_left_deriv_product,map_sub]
  ring

theorem cluster_pair_series (z : Fin s → ℂ) :
    series (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w z =
      StaticD01.Plane.c (eval (z ∘ clusterRight r) (G (w ∘ clusterRight r))) *
        series i j F (w ∘ clusterLeft r) (z ∘ clusterLeft r) := by
  simp only [series,cluster_regular_factor,cluster_leftbar_factor,cluster_rightbar_factor,
    cluster_get_factor,map_mul,cluster_pair_shift_left,cluster_pair_shift_right,Function.comp_apply]
  ring

theorem cluster_pair_coeff {p : ℕ} (o : Order p) (z : Fin s → ℂ) :
    StaticD01.Plane.coeffAt o
        (series (clusterLeft r i) (clusterLeft r j) (clusterTensorLift r F G) w z) =
      eval (z ∘ clusterRight r) (G (w ∘ clusterRight r)) *
        StaticD01.Plane.coeffAt o (series i j F (w ∘ clusterLeft r) (z ∘ clusterLeft r)) := by
  rw [cluster_pair_series]
  simp only [StaticD01.Plane.coeffAt,StaticD01.Plane.c,Polynomial.coeff_C_mul]

end
end FQHEResearch.StaticD05
