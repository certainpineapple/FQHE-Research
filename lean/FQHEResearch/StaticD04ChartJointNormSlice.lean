import FQHEResearch.StaticD04ChartJointNormRadiusBase

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

theorem normalized_joint_mass_slice {u : ι → Word (a+1)} {v : κ → Word (b+1)}
    (hv : Separated l v)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℝ)
    (w : Pattern (a+1)) :
    (∑ g : Pattern (b+1),
      ‖(∑ j,clusterTensorLift r
        (normalizedComplexGuiding (l+1) u (fun i=>(z i j:ℂ))) (normalizedBasis (l+1) v j))
        (clusterPatternEquiv r (w,g))‖^2) =
      ∑ j,metric (v j) 0*‖normalizedGuiding (l+1) u (fun i=>z i j) w‖^2 := by
  have hE (g : Pattern (b+1)) (j : κ) :
    clusterTensorLift r
      (normalizedComplexGuiding (l+1) u (fun i=>(z i j:ℂ))) (normalizedBasis (l+1) v j)
      (clusterPatternEquiv r (w,g)) =
      rename (clusterLeft r) (normalizedGuiding (l+1) u (fun i=>z i j) w) *
      rename (clusterRight r) (normalizedBasis (l+1) v j g) := by
    change clusterTensorLift r
      (normalizedComplexGuiding (l+1) u (fun i=>(z i j:ℂ))) (normalizedBasis (l+1) v j)
      (clusterPattern r w g)=_
    unfold clusterTensorLift
    rw [show clusterPattern r w g ∘ clusterLeft r=w from funext (clusterPattern_left r w g),
      show clusterPattern r w g ∘ clusterRight r=g from funext (clusterPattern_right r w g),
      real_normalized_complex]
  calc
    _ = ∑ g : Pattern (b+1),‖∑ j : κ,
      rename (clusterLeft r) (normalizedGuiding (l+1) u (fun i=>z i j) w) *
      rename (clusterRight r) (normalizedBasis (l+1) v j g)‖^2 := by
      refine Finset.sum_congr rfl fun g _=>?_
      rw [Finset.sum_apply]
      exact congrArg (fun Q : P s => ‖Q‖^2) (Finset.sum_congr rfl fun j _=>hE g j)
    _ = _ := tensor_norm_orthogonal_sum r
      (fun j : κ=>normalizedGuiding (l+1) u (fun i=>z i j) w)
      (normalizedBasis (l+1) v) (fun j : κ=>metric (v j) 0)
      (normalized_basis_gram hv)

end
end FQHEResearch.StaticD05.ChartBinding
