import FQHEResearch.StaticD04Leibniz
import FQHEResearch.PairedH03Grading

/-! Exact orthogonal removal of one guiding coordinate. No chosen
orthonormal completion, infinite Hilbert-space projection, or new
analytic assumption is needed. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

def axisVacuum (v : Axis s) : P s →+* P s :=
  eval₂Hom C (fun i => X i-C (v i:ℂ)*linear v)

@[simp] theorem axisVacuum_X (v : Axis s) (i : Fin s) :
    axisVacuum v (X i)=X i-C (v i:ℂ)*linear v := eval₂Hom_X' _ _ _

@[simp] theorem axisVacuum_C (v : Axis s) (c : ℂ) :
    axisVacuum v (C c)=C c := eval₂Hom_C _ _ _

private theorem lower_axis_X (v : Axis s) (i : Fin s) :
    lower v (X i : P s)=C (v i:ℂ) := by
  simp [lower_apply,pderiv_X,Pi.single_apply]

/-- The coordinate map removes all occupation along v. -/
theorem axisVacuum_lower (v : Axis s) (hv : dot v v=1) (f : P s) :
    lower v (axisVacuum v f)=0 := by
  have hX (i : Fin s) : lower v (axisVacuum v (X i))=0 := by
    rw [axisVacuum_X,map_sub,lower_axis_X,C_mul',map_smul,lower_linear,hv]
    simp
    rw [← IsScalarTower.algebraMap_smul ℂ (v i) (1 : P s),
      MvPolynomial.smul_eq_C_mul,mul_one]
    change C (v i:ℂ)-C (v i:ℂ)=0
    exact sub_self _
  induction f using MvPolynomial.induction_on with
  | C c => simp [lower_apply]
  | add f g hf hg => simp only [map_add,hf,hg,zero_add]
  | mul_X f i hf => rw [map_mul,lower_mul,hf,hX,zero_mul,mul_zero,zero_add]

/-- The difference from the vacuum restriction is an actual multiple
of the removed coordinate. This replaces a full oscillator expansion. -/
theorem axisVacuum_diff (v : Axis s) (f : P s) :
    ∃ g : P s, f-axisVacuum v f=linear v*g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add f g hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      refine ⟨a+b,?_⟩
      rw [map_add]
      calc
        _ = (f-axisVacuum v f)+(g-axisVacuum v g) := by ring
        _ = _ := by rw [ha,hb]; ring
  | mul_X f i hf =>
      obtain ⟨g,hg⟩ := hf
      refine ⟨g*X i+axisVacuum v f*C (v i:ℂ),?_⟩
      rw [map_mul,axisVacuum_X]
      calc
        _ = (f-axisVacuum v f)*X i+axisVacuum v f*C (v i:ℂ)*linear v := by ring
        _ = _ := by rw [hg]; ring

/-- Orthogonality to the removed part follows from the actual Fischer
creation/annihilation adjunction. -/
theorem axisVacuum_inner_left (v : Axis s) (f : P s) {g : P s}
    (hg : lower v g=0) :
    ⟪f,g⟫_ℂ=⟪axisVacuum v f,g⟫_ℂ := by
  obtain ⟨h,hh⟩ := axisVacuum_diff v f
  have he := inner_linear v h g
  rw [← hh,hg,inner_zero_right,inner_sub_left] at he
  exact sub_eq_zero.mp he

theorem axisVacuum_inner_right (v : Axis s) (f : P s) {g : P s}
    (hg : lower v g=0) :
    ⟪g,f⟫_ℂ=⟪g,axisVacuum v f⟫_ℂ := by
  rw [← inner_conj_symm, axisVacuum_inner_left v f hg, inner_conj_symm]

theorem axisVacuum_of_lower_zero (v : Axis s) (hv : dot v v=1) {f : P s}
    (hf : lower v f=0) : axisVacuum v f=f := by
  have hz : lower v (f-axisVacuum v f)=0 := by
    rw [map_sub,hf,axisVacuum_lower v hv,sub_zero]
  have he := axisVacuum_inner_left v f hz
  have hself : ⟪f-axisVacuum v f,f-axisVacuum v f⟫_ℂ=0 := by
    rw [inner_sub_left,he,sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm

/-- Any orthogonal directional derivative commutes with the vacuum map.
This is the key actual internal-pair property for later projections. -/
theorem axisVacuum_lower_comm (v w : Axis s) (hvw : dot w v=0) (f : P s) :
    lower w (axisVacuum v f)=axisVacuum v (lower w f) := by
  have hX (i : Fin s) :
      lower w (axisVacuum v (X i))=axisVacuum v (lower w (X i)) := by
    rw [axisVacuum_X,map_sub,lower_axis_X,C_mul',map_smul,lower_linear,hvw]
    simp [lower_axis_X]
  induction f using MvPolynomial.induction_on with
  | C c => simp [lower_apply]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
      rw [map_mul,lower_mul,hf,hX,lower_mul,map_add,map_mul,map_mul]

theorem axisVacuum_grade (v : Axis s) {d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (axisVacuum v f).IsHomogeneous d := by
  rw [← support_sum_monomial_coeff f,map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hX (i : Fin s) :
      (X i-C (v i:ℂ)*linear v).IsHomogeneous 1 := by
    apply (isHomogeneous_X ℂ i).sub
    simpa only [zero_add] using
      (isHomogeneous_C (Fin s) (v i:ℂ)).mul (linear_grade v)
  have h := PairedH03.homogeneous_eval
    (g:=fun i => X i-C (v i:ℂ)*linear v) (w:=fun _=>1)
    hX m (coeff m f)
  have hd := grade_sum hf (mem_support_iff.mp hm)
  change (axisVacuum v (monomial m (coeff m f))).IsHomogeneous
    (PairedH03.mass (fun _ : Fin s=>1) m) at h
  simpa only [PairedH03.mass,mul_one,hd] using h

end
end FQHEResearch.StaticD04
