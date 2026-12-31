import FQHEResearch.StaticD04ChartJointNormRadius
import FQHEResearch.StaticD04ChartUnitLocalBare

/-! Transport a certified real chart minimizer to an actual normalized
relative physical minimizer, with no increase of the original lift
radius. The constraint and exact minimum were established separately. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem physical_isolated_radius {f : P (n+1)} (A : Sector l d f ι)
    (hf : Relative (n+1) d f) (v : Axis (n+1)) (hv : dot v v=1) (hc : ∀ i j,v i=v j)
    (R : ℝ) {x : ι → ℝ} (hx : x∈fixed A.localBlock.low A.input)
    (hm : minimum (A.localBlock.contact 0) (fixed A.localBlock.low A.input)=A.localBlock.contact 0 x)
    (hn : ratioA A.localBlock x≤R) :
    ∃ F∈relativeLocalLifts l d (unitLocalBare f),
      localEnergy (l+1) F=A.localBlock.alone ∧ waveFischerMass F≤R := by
  let Y := normalizedGuiding (l+1) A.words x
  let g := localNormFactor (n+1) • f
  let c : ℂ := 1/(‖g‖:ℂ)
  let Z := uniformCOMProject v Y
  have hg : Relative (n+1) d g := by
    unfold g
    rw [← C_mul']
    exact hf.scale _
  have hY : Y∈fullLocalLifts l d g := by
    unfold Y g
    rw [← real_normalized_complex,normalized_local_lifts_image A]
    exact ⟨fun i=>(x i:ℂ),fun i hi=>congrArg Complex.ofReal (hx i hi),rfl⟩
  have hZ : Z∈relativeLocalLifts l d g :=
    uniform_com_full_to_relative v hv hc hg hY
  have hE : localEnergy (l+1) Y=A.localBlock.contact 0 x :=
    exact_signed_chart_energy l A.words x
  have hM : localEnergy (l+1) Z=A.localBlock.contact 0 x := by
    apply le_antisymm
    · exact (uniform_com_local_le v hv hc _ _).trans_eq hE
    · rw [← hm,← relative_chart_minimum A hf v hv hc]
      exact minimum_le (fun F _=>local_energy_nonneg _ F) hZ
  have hmass : waveFischerMass Z≤StaticD03.mass (A.localBlock.metric 0) x := by
    have ht := uniform_com_mass_le v hv Y
    rw [normalized_guiding_mass A.basis.separated x] at ht
    exact ht
  have hnorm : ‖g‖^2=A.localBlock.normSq 0 := local_input_norm_exact A
  have hng : ‖g‖≠0 := fun he=>by
    rw [he,zero_pow (by decide : 2≠0)] at hnorm
    exact A.localBlock.norm_pos.ne' hnorm.symm
  have hcs : ‖c‖^2=1/A.localBlock.normSq 0 := by
    unfold c
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_pow,one_pow,hnorm]
  refine ⟨c • Z,relative_lifts_scalar c hZ,?_ ,?_⟩
  · rw [local_energy_scalar,hM,hcs,Block.alone]
    have hm' : minimum (A.localBlock.contact 0) (fixed A.localBlock.low A.localBlock.input)=A.localBlock.contact 0 x := hm
    rw [hm']
    ring
  · rw [wave_mass_scale,hcs]
    have H := mul_le_mul_of_nonneg_left hmass (one_div_nonneg.mpr A.localBlock.norm_pos.le)
    exact H.trans (by simpa [ratioA,div_eq_mul_inv,mul_comm] using hn)

end
end FQHEResearch.StaticD05.ChartBinding
