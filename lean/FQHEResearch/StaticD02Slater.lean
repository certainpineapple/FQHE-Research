import FQHEResearch.StaticD02Orbits
import FQHEResearch.StaticD02Rows

/-! Transport the alternating-tensor model to a basis adapted to the physical levels. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def orbitIndex (m : ℕ) : Level m ≃ Label m :=
  Fintype.equivOfCardEq (by
    simp only [Level, Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)

def orbitBasis (m : ℕ) : Basis (Label m) ℂ (Label m → ℂ) :=
  ((levelBasis m).map (oneBody m).symm).reindex (orbitIndex m)

def orbitMatrix (m : ℕ) (a b : Label m) : ℂ := orbitBasis m b a

theorem orbit_column (k : Level m) :
    oneBody m (fun a => orbitMatrix m a (orbitIndex m k)) = levelBasis m k := by
  change oneBody m (orbitBasis m (orbitIndex m k)) = _
  rw [orbitBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
    LinearEquiv.apply_symm_apply]

theorem orbit_injective (m : ℕ) : Function.Injective (chargedMatrixApply (orbitMatrix m)) := by
  intro x y h
  apply funext
  apply (Fintype.linearIndependent_iffₛ.mp (orbitBasis m).linearIndependent) x y
  funext a
  have ha := congrFun h a
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chargedMatrixApply, orbitMatrix,
    mul_comm] using ha

def inLevels (m n : ℕ) : Exterior m n ≃ₗ[ℂ] Exterior m n :=
  linearEquivOfInjective (transform (orbitMatrix m) n) (by
    intro T U h
    exact Subtype.ext (chargedTensorTransform_injective _ (orbit_injective m) n
      (congrArg Subtype.val h))) rfl

/-- One Slater determinant with the indicated occupied orbitals. -/
def slater (S : chargedWedgeIndex (m+2) n) : Exterior m n :=
  inLevels m n (chargedWedgeBasisTensor S)

theorem slater_wave (S : chargedWedgeIndex (m+2) n) (s : Sample n) :
    wave n m (slater S).val s =
      ∑ r, (chargedWedgeBasisTensor S).val r *
        ∏ i, ∑ a, orbitMatrix m a (r i) * mode (s i) a :=
  transformed_wave (orbitMatrix m) (chargedWedgeBasisTensor S) s

theorem unit_wedge (S : chargedWedgeIndex (m+2) n) :
    chargedLiteralExteriorTensorEquiv m n (Pi.single S 1) = chargedWedgeBasisTensor S := by
  apply (chargedWedgeCoordinateEquiv (m+2) n).injective
  rw [chargedLiteralExteriorTensorEquiv, LinearEquiv.apply_symm_apply]
  funext U
  change (Pi.single S 1 : chargedLiteralExterior m n) U =
    (chargedWedgeBasisTensor S).val (chargedWedgeTuple U)
  simp only [chargedWedgeBasisTensor_eval, Pi.single_apply, eq_comm]

end
end FQHEResearch.StaticD02
