import FQHEResearch.StaticD04PhysicalIsolatedRadius
import FQHEResearch.StaticD04FiveExactLocalBinding
import FQHEResearch.StaticD07Radii

/-! Abstract normalized north-cluster minimizing lift from the exact
radius witness. Keep the concrete TK 19-coordinate certificate out
of the elaboration of this geometric lemma. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d04_north_minimizing_lift_of_radius (l : ℕ) {B : ℝ} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Chart.Sector l (3*l) (Plane.vandermonde^l) ι)
    (D : Chart.Sector l l (delta^l) κ)
    (hR : StaticD07.Radii A.localBlock D.localBlock B) :
    ∃ F∈Lifts (3*l) (normalizedTriple l),
      (∑ k,tripleEdge (l+1) k F)=actualNorthEnergy (l+1) ∧ waveFischerMass F≤B := by
  classical
  obtain ⟨x,hx,hm,hr⟩ := hR.single
  have hrel:=ChartBinding.trimer_bare_relative l
  obtain ⟨F,hF,hE,hM⟩:=ChartBinding.physical_isolated_radius A hrel
    (unitUniformAxis 3) (unit_uniform_axis_unit (by decide)) (fun _ _=>rfl) B hx hm hr
  rw [ChartBinding.unit_local_bare_eq _ (vandermonde_ne l)] at hF
  change F∈ChartBinding.relativeLocalLifts l (3*l) (normalizedTriple l) at hF
  have H:=ChartBinding.normalized_relative_local_energy A hrel
    (unitUniformAxis 3) (unit_uniform_axis_unit (by decide)) (fun _ _=>rfl)
  change StaticD03.minimum (ChartBinding.localEnergy (l+1))
    (ChartBinding.relativeLocalLifts l (3*l) (ChartBinding.unitLocalBare (Plane.vandermonde^l)))=
      A.localBlock.alone at H
  rw [ChartBinding.unit_local_bare_eq _ (vandermonde_ne l)] at H
  change minimum (ChartBinding.localEnergy (l+1)) (ChartBinding.relativeLocalLifts l (3*l) (normalizedTriple l))=
    A.localBlock.alone at H
  rw [ChartBinding.local_trimer_relative_minimum] at H
  refine ⟨F,hF.1,?_,hM⟩
  calc
    _=ChartBinding.localEnergy (l+1) F:=(ChartBinding.local_energy_trimer (l+1) F).symm
    _=A.localBlock.alone:=hE
    _=trimer (l+1) (3*l) (normalizedTriple l):=H.symm
    _=actualNorthEnergy (l+1):=by simp [actualNorthEnergy]

end
end FQHEResearch.StaticD05.Sector
