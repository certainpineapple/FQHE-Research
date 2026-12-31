import FQHEResearch.StaticD04ChartNormalizedJointEnergy
import FQHEResearch.StaticD03Poles
import FQHEResearch.StaticD05FivePartitionNearTail
import FQHEResearch.StaticD05FiveLocalInputSplit

/-! Literal original δ_p as difference of normalized physical
relative cluster Schur minima (five and four particle partitions).
The positive constants are the original chart constants, not a
replacement lower bound. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem unit_local_bare_eq {n : ℕ} (f : P (n+1)) (hf : f≠0) :
    unitLocalBare f=C ((‖f‖⁻¹:ℝ):ℂ)*f := by
  unfold unitLocalBare localNormFactor
  have hpos : 0<(Real.sqrt ((n+1).factorial:ℝ)) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hn : ‖f‖≠0 := norm_ne_zero_iff.mpr hf
  rw [norm_smul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
    ← mul_smul, C_mul']
  congr 1
  push_cast
  field_simp [hpos.ne',hn]
  <;> ring

theorem trimer_bare_relative (l : ℕ) : Relative 3 (3*l) (Plane.vandermonde^l) := by
  have h := ((relative_difference_pow (0:Fin 3) 1 l).mul
    (relative_difference_pow (0:Fin 3) 2 l)).mul
      (relative_difference_pow (1:Fin 3) 2 l)
  simpa [Plane.vandermonde,Fin.prod_univ_three,factor,StaticD03.Plane.edge,
    JainDifferencePrime.difference,mul_pow,show l+l+l=3*l by omega] using h

theorem exact_physical_five_delta (l : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    minimum (jointPhysicalEnergy r (l+1))
      (jointRelativeLifts r l (3*l) l
        (rename (clusterLeft r) (normalizedTriple l)*
          rename (clusterRight r) (normalizedDimer l))) -
      minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l)) =
        Chart.deltaP l := by
  classical
  let A:=Chart.north l l (.inl rfl)
  let B:=Chart.south l l (.inl rfl)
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

theorem exact_physical_five_delta_positive (l : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    0<minimum (jointPhysicalEnergy r (l+1))
      (jointRelativeLifts r l (3*l) l
        (rename (clusterLeft r) (normalizedTriple l)*
          rename (clusterRight r) (normalizedDimer l))) -
      minimum (localEnergy (l+1)) (relativeLocalLifts l (3*l) (normalizedTriple l)) := by
  rw [exact_physical_five_delta]
  exact Chart.deltaP_pos l

theorem lower_dimer_input (j : ℕ) : Input (j+2) j (delta^j) := by
  have H := Chart.south_input j j (.inl rfl)
  refine ⟨H.nonzero,?_,H.degree,H.real⟩
  intro i k hne w
  rw [H.stats i k hne w,pow_add]
  norm_num

def lowerDimer (j : ℕ) :
    Sector (j+2) j (delta^j) (Occupation 2 (j+2) j) :=
  Sector.make _ (representative_basis 2 (j+2) j) (lower_dimer_input j)

def fourDelta (j : ℕ) : ℝ :=
  Block.plane (lowerDimer j).localBlock (Chart.south (j+2) (j+2) (.inl rfl)).localBlock -
    (lowerDimer j).localBlock.alone

theorem four_delta_positive (j : ℕ) : 0<fourDelta j :=
  Block.plane_gap _ _ (Chart.dimer_strict _ (lowerDimer j).basis.degree
    (lowerDimer j).basis.separated) (Sector.south_contact _)

theorem exact_physical_four_delta (j : ℕ) (r : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    minimum (jointPhysicalEnergy r (j+3))
      (jointRelativeLifts r (j+2) j (j+2)
        (rename (clusterLeft r) (normalizedDimer j)*
          rename (clusterRight r) (normalizedDimer (j+2)))) -
      minimum (localEnergy (j+3)) (relativeLocalLifts (j+2) j (normalizedDimer j)) =
        fourDelta j := by
  classical
  let A:=lowerDimer j
  let B:=Chart.south (j+2) (j+2) (.inl rfl)
  have ha := relative_difference_pow (0:Fin 2) 1 j
  have hb := relative_difference_pow (0:Fin 2) 1 (j+2)
  have he := exact_normalized_joint_energy A B r (unitUniformAxis 2) (unitUniformAxis 2)
    (unit_uniform_axis_unit (by decide)) (unit_uniform_axis_unit (by decide))
    (fun _ _=>rfl) (fun _ _=>rfl) ha hb
  letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
  simp only [unitJointBare,unit_local_bare_eq _ (pow_ne_zero j delta_ne),
    unit_local_bare_eq _ (pow_ne_zero (j+2) delta_ne)] at he
  change minimum (jointPhysicalEnergy r (j+3))
    (jointRelativeLifts r (j+2) j (j+2) (rename (clusterLeft r) (normalizedDimer j)*
      rename (clusterRight r) (normalizedDimer (j+2))))=_ at he
  rw [he]
  have hs := normalized_relative_local_energy A ha (unitUniformAxis 2)
    (unit_uniform_axis_unit (by decide)) (fun _ _=>rfl)
  change minimum (localEnergy (j+3)) (relativeLocalLifts (j+2) j (unitLocalBare (delta^j))) = _ at hs
  rw [unit_local_bare_eq _ (pow_ne_zero j delta_ne)] at hs
  change minimum (localEnergy (j+3)) (relativeLocalLifts (j+2) j (normalizedDimer j))=_ at hs
  rw [hs]
  rfl

end
end FQHEResearch.StaticD05.ChartBinding
