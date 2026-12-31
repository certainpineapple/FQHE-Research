import FQHEResearch.StaticD05ActualJointNearMinimum

/-! North-only form is independently strictly positive on the true
joint local sector. A compact sublevel excludes near-input lifts
with north energy below the exact trimer minimum. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 Metric MvPolynomial
open scoped StaticD04
noncomputable section

def jointActualNorthEnergy (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (F : actualJointSpace p r) : ℝ := jointNorthEnergy p r F.val.val

private theorem north_continuous_generic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (S : Submodule ℂ E)
    (L : E→ₗ[ℂ] Wave 5) {p : ℕ} (hp : p=1 ∨ p=2) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    Continuous (fun F : S=>jointNorthEnergy p r (L F.val)) := by
  have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  unfold jointNorthEnergy
  refine continuous_finset_sum _ fun k _=>?_
  exact actual_contact_continuous_of_linear (L.comp S.subtype) hp (fun h=>edge_ne k (hi h))

theorem joint_actual_north_form {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : Form (jointActualNorthEnergy p r) where
  cont := north_continuous_generic (actualJointSpace p r)
    (actualWaveDegreeSpace 5 (4*(p-1))).subtype hp r
  scale a F := by
    have he : a • F=(a:ℂ) • F := by
      rw [← IsScalarTower.algebraMap_smul ℂ a F] <;> rfl
    rw [he]
    change jointNorthEnergy p r ((a:ℂ) • F.val.val)=a^2*jointNorthEnergy p r F.val.val
    have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
    have hN (k : Fin 3) := actual_contact_smul hp
      (fun h=>edge_ne k (hi h)) F.val.val (a:ℂ)
    simp only [jointNorthEnergy,hN,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
  nonneg F := joint_north_nonneg p r F.val.val

theorem joint_actual_north_form_strict {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : Strict (jointActualNorthEnergy p r) := by
  intro F hF
  apply lt_of_le_of_ne (joint_north_nonneg p r F.val.val)
  exact fun h=>hF (joint_north_kernel_zero hp F h.symm)

end
end FQHEResearch.StaticD05
