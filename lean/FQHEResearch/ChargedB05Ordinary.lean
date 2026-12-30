import FQHEResearch.JainA05RankStabilityLocalDet
import FQHEResearch.ChargedB01PowerStatistics

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Matrix JainA05RankStability.Exterior

/-! Throughout, N=q+1, m is the effective flux and the Jastrow
degree in a single slot is p*q. The quotient uses the whole B01
exterior image, without a restriction on the pattern of holes. -/

noncomputable abbrev Shell (p m q : ℕ) := chargedPowerLiteralE p m q

noncomputable def ordinary (p m q : ℕ) : Submodule ℂ (P q) :=
  LinearMap.range (chargedPowerLiteralProjection p m q)

abbrev MatrixRows (m q : ℕ) := Matrix (Fin (q+1)) (Fin 2 × Fin (m+2)) ℂ

variable {q m p : ℕ}

noncomputable def wedge (V : MatrixRows m q) : chargedLiteralExterior m (q+1) :=
  chargedWedgeCoordinateEquiv (m+2) (q+1) ⟨chargedWedgeTensor V,chargedWedgeTensor_alt _⟩

noncomputable def rows (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (V : MatrixRows m q)
    (i : Fin (q+1)) : Row :=
  (chargedPowerLiteralRowEquiv p m q hp hm (V i)).val

theorem rows_mem (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (V : MatrixRows m q)
    (i : Fin (q+1)) : rows hp hm V i ∈ Shell p m q :=
  (chargedPowerLiteralRowEquiv p m q hp hm (V i)).prop

theorem rows_all (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (R : Fin (q+1) → Row)
    (hR : ∀ i, R i ∈ Shell p m q) : ∃ V : MatrixRows m q, rows hp hm V = R := by
  refine ⟨Matrix.of fun i => (chargedPowerLiteralRowEquiv p m q hp hm).symm
    ⟨R i,hR i⟩,?_⟩
  funext i
  exact congrArg Subtype.val ((chargedPowerLiteralRowEquiv p m q hp hm).apply_symm_apply
    ⟨R i,hR i⟩)

theorem project_wedge (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (V : MatrixRows m q) :
    chargedPowerLiteralProjection p m q (wedge V) = localDet p (rows hp hm V) := by
  have he : rows hp hm V = fun i => ∑ b, V i b •
      powerBasis (chargedPowerKappa p (m+2) (q+1)) (chargedPowerC p) b :=
    funext fun i => literalRow_expansion hp hm (V i)
  rw [he,localDet_power]
  simp only [chargedPowerLiteralProjection,LinearMap.comp_apply,LinearEquiv.coe_coe,
    chargedLiteralExteriorTensorEquiv,wedge,LinearEquiv.symm_apply_apply]
  rfl

theorem ordinary_mem (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (R : Fin (q+1) → Row)
    (hR : ∀ i, R i ∈ Shell p m q) : localDet p R ∈ ordinary p m q := by
  obtain ⟨V,rfl⟩ := rows_all hp hm R hR
  exact ⟨wedge V,project_wedge hp hm V⟩

theorem ordinary_le (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (W : Submodule ℂ (P q))
    (hW : ∀ R : Fin (q+1) → Row, (∀ i, R i ∈ Shell p m q) → localDet p R ∈ W) :
    ordinary p m q ≤ W := by
  rintro _ ⟨x,rfl⟩
  rw [chargedLiteralWedge_span m (q+1) hm x,map_sum]
  apply W.sum_mem
  intro S _
  rw [map_smul]
  apply W.smul_mem
  let V := chargedLiteralRowsMatrix m (q+1) hm (chargedLiteralWedgeBasisRows m (q+1) hm S)
  change chargedPowerLiteralProjection p m q (wedge V) ∈ W
  rw [project_wedge hp hm]
  exact hW _ (rows_mem hp hm V)

end FQHEResearch.Exciton
