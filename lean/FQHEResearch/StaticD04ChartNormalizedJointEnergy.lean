import FQHEResearch.StaticD04ChartExactRelativeJointMinimum
import FQHEResearch.StaticD04ChartNormalizedIsolatedEnergy
import FQHEResearch.StaticD04ChartUnitLocalBare
import FQHEResearch.StaticD05ClusterTensorNorm

/-! Exact physical normalized joint Schur endpoint for arbitrary p.
The joint input is the actual product of the two normalized bare
local states; the whole correlated complex lift space scales, not just
the minimizing trial. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

theorem joint_relative_scalar (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (c : ℂ) {f : P s} {F : Wave s} (hF : F∈jointRelativeLifts r l d e f) :
    c • F∈jointRelativeLifts r l d e (c • f) := by
  refine ⟨by simp [Pi.smul_apply,hF.1],?_ ,?_⟩
  · intro m w
    change sliceWaveLinear r m w (c • F)∈_
    rw [map_smul]
    exact (actualLocalSpace a (l+1) d).smul_mem _ (hF.2.1 m w)
  · intro m w
    change sliceWaveLinear (flipClusterEquiv r) m w (c • F)∈_
    rw [map_smul]
    exact (actualLocalSpace b (l+1) e).smul_mem _ (hF.2.2 m w)

theorem joint_relative_scalar_image (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (c : ℂ) (hc : c≠0) (f : P s) :
    jointRelativeLifts r l d e (c • f) =
      (fun F=>c • F) '' jointRelativeLifts r l d e f := by
  ext F
  constructor
  · intro hF
    have h := joint_relative_scalar r c⁻¹ hF
    rw [← mul_smul,inv_mul_cancel₀ hc,one_smul] at h
    refine ⟨c⁻¹ • F,h,?_⟩
    change c • (c⁻¹ • F)=F
    rw [← mul_smul,mul_inv_cancel₀ hc,one_smul]
  · rintro ⟨G,hG,rfl⟩
    exact joint_relative_scalar r c hG

theorem joint_energy_scalar (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (p : ℕ) (c : ℂ) (F : Wave s) :
    jointPhysicalEnergy r p (c • F)=‖c‖^2*jointPhysicalEnergy r p F := by
  simp only [jointPhysicalEnergy,actual_contact_scale,Finset.mul_sum,mul_add]

theorem joint_bare_norm_exact {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ) (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) :
    ‖jointBare A B r‖^2=A.localBlock.normSq 0*B.localBlock.normSq 0 := by
  unfold jointBare
  rw [Sector.cluster_tensor_norm,mul_pow,local_input_norm_exact A,local_input_norm_exact B]

def unitJointBare (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (f : P (a+1)) (g : P (b+1)) : P s :=
  rename (clusterLeft r) (unitLocalBare f)*rename (clusterRight r) (unitLocalBare g)

theorem unit_joint_bare_factor {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ) (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) :
    unitJointBare r f g=(1/(‖jointBare A B r‖:ℂ)) • jointBare A B r := by
  unfold unitJointBare unitLocalBare jointBare
  rw [Sector.cluster_tensor_norm]
  simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,one_div,Complex.ofReal_mul,mul_inv]
  congr 1 <;> ring

theorem exact_normalized_joint_energy {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (u : Axis (a+1)) (v : Axis (b+1))
    (hu : dot u u=1) (hv : dot v v=1) (hc : ∀ i j,u i=u j) (hd : ∀ i j,v i=v j)
    (hf : Relative (a+1) d f) (hg : Relative (b+1) e g) :
    minimum (jointPhysicalEnergy r (l+1)) (jointRelativeLifts r l d e (unitJointBare r f g)) =
      Block.plane A.localBlock B.localBlock := by
  have hpos := mul_pos A.localBlock.norm_pos B.localBlock.norm_pos
  have hn : ‖jointBare A B r‖≠0 := by
    intro h
    have he := joint_bare_norm_exact A B r
    rw [h,zero_pow (by decide : 2≠0)] at he
    linarith
  let c : ℂ := 1/(‖jointBare A B r‖:ℂ)
  have hnc : c≠0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  have hne : (jointRelativeLifts r l d e (jointBare A B r)).Nonempty := by
    have H : (jointFullLifts r l d e (jointBare A B r)).Nonempty := by
      rw [normalized_joint_full_image A B r]
      exact ⟨_,⟨fun i j=>((A.input i*B.input j:ℝ):ℂ),fun _ _ _ _=>rfl,rfl⟩⟩
    obtain ⟨F,hF⟩:=H
    exact ⟨_,both_com_to_relative A B r u v hu hv hc hd hf hg hF⟩
  have hnon (F : Wave s) : 0≤jointPhysicalEnergy r (l+1) F :=
    add_nonneg (Finset.sum_nonneg fun q _=>contact_nonneg _ _ _) (Finset.sum_nonneg fun q _=>contact_nonneg _ _ _)
  rw [unit_joint_bare_factor A B r,joint_relative_scalar_image r c hnc]
  unfold minimum
  rw [Set.image_image]
  change minimum (fun F=>jointPhysicalEnergy r (l+1) (c • F))
      (jointRelativeLifts r l d e (jointBare A B r)) = _
  simp only [joint_energy_scalar]
  rw [minimum_scale_positive _ _ hne (fun F _=>hnon F) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnc)),
    exact_relative_joint_minimum A B r u v hu hv hc hd hf hg]
  have hs : ‖c‖^2=1/(A.localBlock.normSq 0*B.localBlock.normSq 0) := by
    unfold c
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_pow,one_pow,joint_bare_norm_exact A B r]
  rw [hs,Block.plane]
  ring

end
end FQHEResearch.StaticD05.ChartBinding
