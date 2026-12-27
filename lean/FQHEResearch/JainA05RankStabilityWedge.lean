import FQHEResearch.JainA05RankStabilityClearing
import Mathlib.Data.Finset.Sort

/-! Paper I, §11. Determinant readout of the cleared wedge.
The change to B01 row coordinates is only made after clearing. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

abbrev Wedge (a r : ℕ) := {T : Finset (Fin (2*a)) // T.card = r}

variable {a r m : ℕ}

noncomputable def pick (T : Wedge a r) := T.val.orderEmbOfFin T.property

/-- A wedge specified by a full list of B01 row coordinates. -/
noncomputable def encode (v : Fin (2*a) → Fin 2 × Fin (m+2) → ℂ)
    (T : Wedge a r) : chargedLiteralExterior m r :=
  chargedWedgeCoordinateEquiv (m+2) r
    ⟨chargedWedgeTensor (Matrix.of fun i => v (pick T i)), chargedWedgeTensor_alt _⟩

/-- Evaluating the exterior tensor on r ordered dual row labels. -/
noncomputable def decode (f : Fin (2*a) → (Fin 2 × Fin (m+2) → ℂ) →ₗ[ℂ] ℂ)
    (U : Wedge a r) : chargedLiteralExterior m r →ₗ[ℂ] ℂ where
  toFun x := ∑ b, (chargedLiteralExteriorTensorEquiv m r x).val b *
    ∏ i, f (pick U i) (Pi.single (b i) 1)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

private theorem dual_sum {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (f : (I → ℂ) →ₗ[ℂ] ℂ) :
    ∑ i, v i * f (Pi.single i 1) = f v := by
  have h : ∑ i, v i • (Pi.single i 1 : I → ℂ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f h

theorem decode_encode (v : Fin (2*a) → Fin 2 × Fin (m+2) → ℂ)
    (f : Fin (2*a) → (Fin 2 × Fin (m+2) → ℂ) →ₗ[ℂ] ℂ)
    (hv : ∀ i j, f i (v j) = if j = i then 1 else 0) (T U : Wedge a r) :
    decode f U (encode v T) = if T = U then 1 else 0 := by
  let A : Matrix (Fin r) (Fin 2 × Fin (m+2)) ℂ := Matrix.of fun i => v (pick T i)
  let B : Matrix (Fin 2 × Fin (m+2)) (Fin r) ℂ :=
    Matrix.of fun b i => f (pick U i) (Pi.single b 1)
  change ∑ b, ((chargedWedgeCoordinateEquiv (m+2) r).symm
    (chargedWedgeCoordinateEquiv (m+2) r
      ⟨chargedWedgeTensor A, chargedWedgeTensor_alt _⟩)).val b * ∏ i, B (b i) i = _
  rw [LinearEquiv.symm_apply_apply]
  change ∑ b, chargedWedgeTensor A b * ∏ i, B (b i) i = _
  rw [chargedWedgeTensor_det_mul]
  have he (i j) : (A*B) i j = if pick T i = pick U j then 1 else 0 := by
    rw [Matrix.mul_apply]
    exact (dual_sum (v (pick T i)) (f (pick U j))).trans (hv _ _)
  split_ifs with h
  · subst U
    have h1 : A * B = 1 := by
      ext i j
      simp only [he, Matrix.one_apply, (pick T).injective.eq_iff]
    rw [h1, Matrix.det_one]
  · have hn : ¬U.val ⊆ T.val := by
      intro hs
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (by rw [T.property,U.property])).symm)
    obtain ⟨u, hu, hnot⟩ := Finset.not_subset.mp hn
    have hmem : u ∈ Set.range (pick U) := by
      rw [pick, Finset.range_orderEmbOfFin]
      exact hu
    obtain ⟨j, rfl⟩ := hmem
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [he, if_neg (show pick T i ≠ pick U j from fun hij =>
      hnot (hij ▸ show pick T i ∈ T.val from Finset.orderEmbOfFin_mem _ _ _))]

variable {p q : ℕ}

noncomputable def rowCoords (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (i : Fin (2*a)) : Fin 2 × Fin (a-2+2) → ℂ :=
  (chargedPowerLiteralRowEquiv p (a-2) q hp hm).symm (clearedRow p q L ha i)

noncomputable def rowRead (L : ℕ) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (i : Fin (2*a)) : (Fin 2 × Fin (a-2+2) → ℂ) →ₗ[ℂ] ℂ :=
  (rowDual L i).comp ((chargedPowerLiteralE p (a-2) q).subtype.comp
    (chargedPowerLiteralRowEquiv p (a-2) q hp hm).toLinearMap)

theorem clearedWedge_eval (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (T U : Wedge a r) :
    decode (rowRead L hp hm) U (encode (rowCoords L ha hp hm) T) =
      if T = U then 1 else 0 := by
  apply decode_encode
  intro i j
  simp only [rowRead, rowCoords, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
  exact rowDual_apply p q L ha i j

end FQHEResearch.JainA05RankStability.Exterior
