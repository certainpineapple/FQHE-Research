import FQHEResearch.StaticD04ChartRelativeMinimum

/-! Physical normalized local lift energy: scale the entire
unrestricted complex affine lift space by the bare state's norm.
The denominator is the actual Fischer input norm. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

theorem relative_lifts_scalar (c : ℂ) {f : P (n+1)}
    {F : Wave (n+1)} (hF : F∈relativeLocalLifts l d f) :
    c • F∈relativeLocalLifts l d (c • f) := by
  refine ⟨⟨by simp [Pi.smul_apply,hF.1.1],?_⟩,?_⟩
  · intro b
    rw [Pi.smul_apply,← C_mul']
    exact (hF.1.2 b).scale c
  · intro i j hne b
    simp only [Pi.smul_apply,← C_mul',map_mul,rename_C,hF.2 i j hne]
    ring

theorem relative_lifts_scalar_image (c : ℂ) (hc : c≠0) (f : P (n+1)) :
    relativeLocalLifts l d (c • f) =
      (fun F=>c • F) '' relativeLocalLifts l d f := by
  ext F
  constructor
  · intro hF
    have h := relative_lifts_scalar c⁻¹ hF
    rw [← mul_smul,inv_mul_cancel₀ hc,one_smul] at h
    refine ⟨c⁻¹ • F,h,?_⟩
    change c • (c⁻¹ • F)=F
    rw [← mul_smul,mul_inv_cancel₀ hc,one_smul]
  · rintro ⟨G,hG,rfl⟩
    exact relative_lifts_scalar c hG

theorem local_energy_scalar (p : ℕ) (c : ℂ) (F : Wave (n+1)) :
    localEnergy p (c • F)=‖c‖^2*localEnergy p F := by
  simp only [localEnergy,actual_contact_scale,Finset.mul_sum]

theorem minimum_scale_positive {V : Type*} (Q : V → ℝ) (S : Set V)
    (hne : S.Nonempty) (hQ : ∀ x∈S,0≤Q x) {c : ℝ} (hc : 0<c) :
    minimum (fun x=>c*Q x) S = c*minimum Q S := by
  apply le_antisymm
  · have hm : (minimum (fun x=>c*Q x) S)/c≤minimum Q S := by
      apply le_minimum hne
      intro x hx
      rw [div_le_iff₀ hc]
      exact (minimum_le (fun y hy=>mul_nonneg hc.le (hQ y hy)) hx).trans_eq
        (mul_comm c (Q x))
    exact (div_le_iff₀ hc).mp hm |>.trans_eq (mul_comm _ _)
  · apply le_minimum hne
    intro x hx
    exact mul_le_mul_of_nonneg_left (minimum_le hQ hx) hc.le

theorem normalized_relative_local_energy {f : P (n+1)} (A : Sector l d f ι)
    (hf : Relative (n+1) d f) (v : Axis (n+1)) (hv : dot v v=1) (hconst : ∀ i j,v i=v j) :
    minimum (localEnergy (l+1))
      (relativeLocalLifts l d
        ((1/(‖localNormFactor (n+1) • f‖:ℂ)) • (localNormFactor (n+1) • f))) =
      A.localBlock.alone := by
  let g := localNormFactor (n+1) • f
  have hg : Relative (n+1) d g := by
    unfold g
    rw [← C_mul']
    exact hf.scale _
  have hng : 0<‖g‖ := by
    have he : ‖g‖^2=A.localBlock.normSq 0 := local_input_norm_exact A
    have hp := A.localBlock.norm_pos
    by_contra! hn
    have hz : ‖g‖=0 := le_antisymm hn (norm_nonneg _)
    rw [hz,zero_pow (by decide : 2≠0)] at he
    linarith
  let c : ℂ := 1/(‖g‖:ℂ)
  have hc : c≠0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hng.ne')
  have hne : (relativeLocalLifts l d g).Nonempty := by
    have H : (fullLocalLifts l d g).Nonempty := by
      unfold g
      rw [normalized_local_lifts_image A]
      exact ⟨_,⟨fun i=>(A.input i:ℂ),fun _ _=>rfl,rfl⟩⟩
    obtain ⟨F,hF⟩:=H
    exact ⟨_,uniform_com_full_to_relative v hv hconst hg hF⟩
  change minimum (localEnergy (l+1)) (relativeLocalLifts l d (c • g))=_
  rw [relative_lifts_scalar_image c hc]
  unfold minimum
  rw [Set.image_image]
  change minimum (fun F=>localEnergy (l+1) (c • F)) (relativeLocalLifts l d g)=_
  simp only [local_energy_scalar]
  rw [minimum_scale_positive _ _ hne (fun F _=>local_energy_nonneg _ _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)),
    relative_chart_minimum A hf v hv hconst]
  have hs : ‖c‖^2=1/A.localBlock.normSq 0 := by
    unfold c
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_pow,one_pow]
    exact congrArg (1/·) (local_input_norm_exact A)
  rw [hs,Block.alone]
  have hi : A.localBlock.input=A.input := rfl
  rw [hi]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
