import FQHEResearch.StaticD04ExactPhysicalLocalDeltas
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem exact_physical_five_delta_of_sectors (l : ℕ) {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Chart.Sector l (3*l) (Plane.vandermonde^l) ι)
    (B : Chart.Sector l l (delta^l) κ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    minimum (jointPhysicalEnergy r (l+1))
      (jointRelativeLifts r l (3*l) l
        (rename (clusterLeft r) (normalizedTriple l)*
          rename (clusterRight r) (normalizedDimer l))) -
      minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l)) =
        Chart.difference A B := by
  classical
  have ha := trimer_bare_relative l
  have hb := relative_difference_pow (0:Fin 2) 1 l
  have he := exact_normalized_joint_energy A B r (unitUniformAxis 3) (unitUniformAxis 2)
      (unit_uniform_axis_unit (by decide)) (unit_uniform_axis_unit (by decide))
      (fun _ _=>rfl) (fun _ _=>rfl) ha hb
  have hn : delta^l≠0 := by
    letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
    exact pow_ne_zero _ delta_ne
  simp only [unitJointBare,unit_local_bare_eq _ (vandermonde_ne l),unit_local_bare_eq _ hn] at he
  change minimum (jointPhysicalEnergy r (l+1))
    (jointRelativeLifts r l (3*l) l (rename (clusterLeft r) (normalizedTriple l)*
      rename (clusterRight r) (normalizedDimer l)))=_ at he
  rw [he]
  have hs := normalized_relative_local_energy A ha (unitUniformAxis 3)
    (unit_uniform_axis_unit (by decide)) (fun _ _=>rfl)
  change minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (unitLocalBare (Plane.vandermonde^l))) = _ at hs
  rw [unit_local_bare_eq _ (vandermonde_ne l)] at hs
  change minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l))=_ at hs
  rw [hs]
  rfl

end
end FQHEResearch.StaticD05.ChartBinding
