import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace FQHEResearch.JainCalibrationBasis
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Two actual independent calibrations in a specified common
two-direction space give the same entire span. Independence is
certified by two literal linear measurements, not by assuming
the common abstract directions themselves independent. -/
theorem actual_calibrations_span (U V u v : M) (a b c d : ℝ)
    (hu : u=a•U+b•V) (hv : v=c•U+d•V)
    (L₁ L₂ : M →ₗ[ℝ] ℝ)
    (hdet : L₁ u*L₂ v-L₁ v*L₂ u≠0) :
    ∀ x y : ℝ,∃ r s : ℝ,x•U+y•V=r•u+s•v := by
  let Δ := a*d-b*c
  have hΔ : Δ≠0 := by
    intro hz
    apply hdet
    rw [hu,hv]
    simp only [map_add,map_smul,smul_eq_mul]
    have he :
        (a*L₁ U+b*L₁ V)*(c*L₂ U+d*L₂ V)-
          (c*L₁ U+d*L₁ V)*(a*L₂ U+b*L₂ V)=
          Δ*(L₁ U*L₂ V-L₁ V*L₂ U) := by unfold Δ; ring
    rw [he,hz,zero_mul]
  intro x y
  let r := (x*d-y*c)/Δ
  let s := (a*y-b*x)/Δ
  have h1 : r*a+s*c=x := by
    dsimp [r,s,Δ] at hΔ ⊢
    field_simp [hΔ]
    <;> ring
  have h2 : r*b+s*d=y := by
    dsimp [r,s,Δ] at hΔ ⊢
    field_simp [hΔ]
    <;> ring
  refine ⟨r,s,?_⟩
  symm
  calc
    r•u+s•v = (r*a+s*c)•U+(r*b+s*d)•V := by
      rw [hu,hv,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
        add_smul,add_smul]
      abel
    _ = _ := by rw [h1,h2]

/-- Any linear functional annihilating the two actual
calibration states annihilates every common-span state. -/
theorem actual_calibrations_annihilate (U V u v F : M) (a b c d x y : ℝ)
    (hu : u=a•U+b•V) (hv : v=c•U+d•V) (hF : F=x•U+y•V)
    (L₁ L₂ L : M→ₗ[ℝ]ℝ)
    (hdet : L₁ u*L₂ v-L₁ v*L₂ u≠0)
    (hU : L u=0) (hV : L v=0) : L F=0 := by
  obtain ⟨r,s,hr⟩ := actual_calibrations_span U V u v a b c d hu hv L₁ L₂ hdet x y
  rw [hF,hr,map_add,map_smul,map_smul,hU,hV,smul_zero,smul_zero,add_zero]

end FQHEResearch.JainCalibrationBasis
