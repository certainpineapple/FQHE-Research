import FQHEResearch.StaticD04ChartJointNormSlice

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

theorem normalized_joint_mass {u : ι → Word (a+1)} {v : κ → Word (b+1)}
    (hu : Separated l u) (hv : Separated l v)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℝ) :
    waveFischerMass (normalizedJointChart r (l+1) u v (fun i j=>(z i j:ℂ))) =
      ∑ i,∑ j,metric (u i) 0*metric (v j) 0*(z i j)^2 := by
  classical
  unfold waveFischerMass normalizedJointChart
  rw [← Equiv.sum_comp (clusterPatternEquiv r),Fintype.sum_prod_type]
  simp only [normalized_joint_mass_slice hv r z]
  rw [Finset.sum_comm]
  have ht (j : κ) : ∑ w,metric (v j) 0*‖normalizedGuiding (l+1) u (fun i=>z i j) w‖^2 =
      metric (v j) 0 * ∑ i,metric (u i) 0*(z i j)^2 := by
    rw [← Finset.mul_sum]
    exact congrArg (_*·) (normalized_guiding_mass hu (fun i=>z i j))
  simp only [ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring


end
end FQHEResearch.StaticD05.ChartBinding
