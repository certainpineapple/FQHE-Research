import FQHEResearch.StaticD04AllOrderClusterSlice
import FQHEResearch.StaticD05ActualJointFeasibleTensor
import FQHEResearch.StaticD05ClusterMeasure
import FQHEResearch.StaticD05GaussianMixedField

/-! Exact full complex tensor Gram and internal all-order row tensor
factorization. This computes true correlated lift joint matrix
through orthogonality rather than a product variational ansatz. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD01 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {a b s : ℕ}

theorem sphere_cluster_product_complex (r : Fin a ⊕ Fin b ≃ Fin s)
    (f : Sample a → ℂ) (g : Sample b → ℂ) :
    (∫ u, f (u ∘ clusterLeft r)*g (u ∘ clusterRight r) ∂sphere s) =
      (∫ u, f u ∂sphere a)*(∫ u, g u ∂sphere b) := by
  calc
    _ = ∫ x,f (clusterJoin r x ∘ clusterLeft r)*
        g (clusterJoin r x ∘ clusterRight r) ∂((sphere a).prod (sphere b)) :=
      ((cluster_join_measure r).integral_comp' _).symm
    _ = ∫ x,f x.1*g x.2 ∂((sphere a).prod (sphere b)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x=>by dsimp only; rw [cluster_join_left,cluster_join_right]
    _ = _ := integral_prod_mul f g

theorem cluster_tensor_inner (r : Fin a ⊕ Fin b ≃ Fin s) (f h : P a) (g k : P b) :
    ⟪rename (clusterLeft r) f*rename (clusterRight r) g,
      rename (clusterLeft r) h*rename (clusterRight r) k⟫_ℂ =
      ⟪f,h⟫_ℂ*⟪g,k⟫_ℂ := by
  rw [← (identified _ _).2,← (identified f h).2,← (identified g k).2]
  have he (u : Sample s) :
      product (rename (clusterLeft r) f*rename (clusterRight r) g)
        (rename (clusterLeft r) h*rename (clusterRight r) k) u =
      product f h (u ∘ clusterLeft r)*product g k (u ∘ clusterRight r) := by
    simp [product,evaluate,map_mul,eval_rename,Function.comp_def,star_mul']
    <;> ring
  simp_rw [he]
  exact sphere_cluster_product_complex r _ _

end
end FQHEResearch.StaticD05.Sector

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section
variable {a b s : ℕ}

theorem all_weighted_tensor_left (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ) (F : Wave a) (G : Wave b)
    (u : Pattern a) (w : Pattern b) (o : StaticD01.Order p) (t : Fin 3) :
    allWeightedRow p (clusterLeft r i) (clusterLeft r j)
      (clusterPattern r u w,o,t) (clusterTensorLift r F G) =
      rename (clusterLeft r) (allWeightedRow p i j (u,o,t) F) *
        rename (clusterRight r) (G w) := by
  apply cluster_right_slice_ext r
  intro v
  rw [cluster_right_slice_all_weighted r hne,cluster_tensor_slice_wave,map_smul,
    cluster_right_slice_product]

end
end FQHEResearch.StaticD05
