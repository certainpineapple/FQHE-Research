import FQHEResearch.JainSphereProjectionActual

namespace FQHEResearch.JainSphereProjectionActual
open FQHEResearch.JainSphereChart
open FQHEResearch.JainProjectionWeights

/-- Actual multiple-conjugate chart overlap with the allowed
holomorphic output. This specializes to the three quadratic
conjugate-spinor components, with the same sphere measure as before. -/
theorem anti_multi_overlap (r s a b : ℕ) :
    chartInner (hol r s)
      (fun x φ=>star (hol a b x φ)*hol (r+a) (s+b) x φ)=
        (sphereNorm (r+a) (s+b) : ℂ) := by
  simp_rw [hol,chartMode_conj,chartMode_mul]
  have hk : -(b : ℤ)+((s+b : ℕ):ℤ)=(s : ℤ) := by omega
  rw [hk]
  exact modeInner_diag _ _ _ _ (r+a) (s+b) s (by omega) (by omega)

theorem anti_multi_offdiag (r s a b m k : ℕ) (h : k≠s) :
    chartInner (hol m k)
      (fun x φ=>star (hol a b x φ)*hol (r+a) (s+b) x φ)=0 := by
  simp_rw [hol,chartMode_conj,chartMode_mul]
  have hk : -(b : ℤ)+((s+b : ℕ):ℤ)=(s : ℤ) := by omega
  rw [hk]
  apply modeInner_offdiag
  exact_mod_cast h

private theorem sphereNorm_ratio_two (r s u v : ℕ) :
    sphereNorm u v/sphereNorm r s=
      (sphereNorm u v/sphereNorm (r+1) s)*(sphereNorm (r+1) s/sphereNorm r s) := by
  field_simp [sphereNorm_ne r s,sphereNorm_ne (r+1) s] <;> ring

theorem sphereNorm_uu_ratio (r s : ℕ) :
    sphereNorm (r+2) s/sphereNorm r s=
      (((r:ℝ)+1)*((r:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3)) := by
  rw [sphereNorm_ratio_two r s (r+2) s]
  rw [show r+2=(r+1)+1 by omega,sphereNorm_u_ratio (r+1) s,sphereNorm_u_ratio r s]
  push_cast
  have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
  have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
  field_simp [h2,h3]
  <;> ring

theorem sphereNorm_uv_ratio (r s : ℕ) :
    sphereNorm (r+1) (s+1)/sphereNorm r s=
      (((r:ℝ)+1)*((s:ℝ)+1))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3)) := by
  rw [sphereNorm_ratio_two r s (r+1) (s+1),sphereNorm_v_ratio (r+1) s,sphereNorm_u_ratio r s]
  push_cast
  have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
  have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
  field_simp [h2,h3]
  <;> ring

theorem sphereNorm_vv_ratio (r s : ℕ) :
    sphereNorm r (s+2)/sphereNorm r s=
      (((s:ℝ)+1)*((s:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3)) := by
  have he : sphereNorm r (s+2)/sphereNorm r s=
      (sphereNorm r (s+2)/sphereNorm r (s+1))*(sphereNorm r (s+1)/sphereNorm r s) := by
    field_simp [sphereNorm_ne r s,sphereNorm_ne r (s+1)] <;> ring
  rw [he,show s+2=(s+1)+1 by omega,sphereNorm_v_ratio r (s+1),sphereNorm_v_ratio r s]
  push_cast
  have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
  have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
  field_simp [h2,h3]
  <;> ring

/-- Actual normalized orthogonal projection coefficients for the three
quadratic-conjugate basis components. All share denominator
(F+2)(F+3), where output degree F=r+s. -/
theorem actual_projection_uu (r s : ℕ) :
    projectedCoeff r s (fun x φ=>star (hol 2 0 x φ)*hol (r+2) s x φ)=
      (((((r:ℝ)+1)*((r:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) : ℝ) := by
  unfold projectedCoeff
  have h := anti_multi_overlap r s 2 0
  simp only [Nat.add_zero] at h
  rw [h,hol_norm_actual,←Complex.ofReal_div,sphereNorm_uu_ratio]

theorem actual_projection_uv (r s : ℕ) :
    projectedCoeff r s (fun x φ=>star (hol 1 1 x φ)*hol (r+1) (s+1) x φ)=
      (((((r:ℝ)+1)*((s:ℝ)+1))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) : ℝ) := by
  unfold projectedCoeff
  rw [anti_multi_overlap r s 1 1,hol_norm_actual,←Complex.ofReal_div,sphereNorm_uv_ratio]

theorem actual_projection_vv (r s : ℕ) :
    projectedCoeff r s (fun x φ=>star (hol 0 2 x φ)*hol r (s+2) x φ)=
      (((((s:ℝ)+1)*((s:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) : ℝ) := by
  unfold projectedCoeff
  have h := anti_multi_overlap r s 0 2
  simp only [Nat.add_zero] at h
  rw [h,hol_norm_actual,←Complex.ofReal_div,sphereNorm_vv_ratio]

end FQHEResearch.JainSphereProjectionActual
