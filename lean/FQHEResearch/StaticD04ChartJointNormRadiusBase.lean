import FQHEResearch.StaticD04ChartExactJointEnergy
import FQHEResearch.StaticD04AllPUniformCOM
import FQHEResearch.StaticD05EmbeddedCOMProject
import FQHEResearch.StaticD04ChartJointLeftExactMatrix
import FQHEResearch.StaticD07Radii

/-! Exact Fischer norm of real normalized joint chart coordinates.
Orthogonal spectator basis gives the original tensor metric, so
original certified lift radii transfer to physical lift norms. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def clusterPatternEquiv (r : Fin a ⊕ Fin b ≃ Fin s) : Pattern a × Pattern b ≃ Pattern s where
  toFun z:=clusterPattern r z.1 z.2
  invFun w:=(w ∘ clusterLeft r,w ∘ clusterRight r)
  left_inv z:=Prod.ext (funext (clusterPattern_left r _ _)) (funext (clusterPattern_right r _ _))
  right_inv w:=cluster_pattern_ext r (funext (clusterPattern_left r _ _)) (funext (clusterPattern_right r _ _))

theorem real_normalized_complex (p : ℕ) (u : ι → Word (a+1)) (x : ι → ℝ) :
    normalizedComplexGuiding p u (fun i=>(x i:ℂ))=normalizedGuiding p u x := by
  unfold normalizedComplexGuiding normalizedGuiding
  congr 1
  funext w
  simp [complexSignedGuiding,guidingSigned,guidingSuperpose,Fintype.sum_prod_type,assign,signed]

theorem uniform_com_mass_le (v : Axis s) (hv : dot v v=1) (F : Wave s) :
    waveFischerMass (uniformCOMProject v F)≤waveFischerMass F := by
  unfold waveFischerMass
  refine Finset.sum_le_sum fun b _=>?_
  change ‖axisVacuum v (F b)‖^2≤_
  rw [← axisOccupiedProject_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (axisOccupiedProject_norm_le v hv 0 (F b)) 2

theorem both_embedded_com_mass_le (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : Axis (a+1)) (v : Axis (b+1)) (hu : dot u u=1) (hv : dot v v=1)
    (F : Wave s) :
    waveFischerMass (embeddedCOMProject (flipClusterEquiv r) v (embeddedCOMProject r u F))≤
    waveFischerMass F :=
  (uniform_com_mass_le _ ((cluster_axis_dot _ v v).trans hv) _).trans
    (uniform_com_mass_le _ ((cluster_axis_dot r u u).trans hu) _)

end
end FQHEResearch.StaticD05.ChartBinding
