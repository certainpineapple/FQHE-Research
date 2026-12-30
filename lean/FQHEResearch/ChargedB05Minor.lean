import FQHEResearch.ChargedB05Ordinary

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Matrix JainA05RankStability.Exterior

variable {m p q : ℕ}

noncomputable def entries (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (l : Fin (q+1) → Row →ₗ[ℂ] ℂ) : Matrix (Fin 2 × Fin (m+2)) (Fin (q+1)) ℂ :=
  Matrix.of fun b i => l i (chargedPowerLiteralRowEquiv p m q hp hm (Pi.single b 1)).val

noncomputable def dual (B : Matrix (Fin 2 × Fin (m+2)) (Fin (q+1)) ℂ) :
    chargedLiteralExterior m (q+1) →ₗ[ℂ] ℂ where
  toFun x := ∑ b, (chargedLiteralExteriorTensorEquiv m (q+1) x).val b * ∏ i, B (b i) i
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_assoc]

theorem entries_read (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (l : Fin (q+1) → Row →ₗ[ℂ] ℂ) (V : MatrixRows m q) :
    V * entries hp hm l = Matrix.of (fun i j => l j (rows hp hm V i)) := by
  ext i j
  let L := (l j).comp ((Shell p m q).subtype.comp
    (chargedPowerLiteralRowEquiv p m q hp hm).toLinearMap)
  have he : ∑ b, V i b • (Pi.single b 1 : Fin 2 × Fin (m+2) → ℂ) = V i := by
    funext b
    simp [Finset.sum_apply,Pi.single_apply]
  rw [Matrix.mul_apply]
  change (∑ b, V i b * L (Pi.single b 1)) = L (V i)
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L he

/-- B01 at one more flux turns arbitrary row minors into linear tests
on the electronic polynomial. No assumption on the rank of the
Slater rows is needed. -/
theorem read_minor (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (l : Fin (q+1) → Row →ₗ[ℂ] ℂ) :
    ∃ L : P q →ₗ[ℂ] ℂ, ∀ R : Fin (q+1) → Row, (∀ i, R i ∈ Shell p m q) →
      L (localDet p R) = (Matrix.of fun i j => l j (R i)).det := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr
    (chargedPowerLiteralProjection_injective p m q hp hm))
  refine ⟨(dual (entries hp hm l)).comp g,?_⟩
  intro R hR
  obtain ⟨V,rfl⟩ := rows_all hp hm R hR
  rw [← project_wedge hp hm,LinearMap.comp_apply]
  have he : g (chargedPowerLiteralProjection p m q (wedge V)) = wedge V :=
    DFunLike.congr_fun hg _
  rw [he,← entries_read]
  simp only [dual,wedge,LinearMap.coe_mk,AddHom.coe_mk,chargedLiteralExteriorTensorEquiv,
    LinearEquiv.symm_apply_apply]
  exact chargedWedgeTensor_det_mul _ _

end FQHEResearch.Exciton
