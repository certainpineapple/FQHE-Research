import FQHEResearch.StaticD02Slater

/-! One missing physical orbital indexes a basis of the exterior power. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def occupied (h : q+2 = 2*m+4) (k : Level m) : chargedWedgeIndex (m+2) (q+1) :=
  ⟨Finset.univ.erase (orbitIndex m k), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega⟩⟩

theorem occupied_iff (h : q+2 = 2*m+4) (k j : Level m) :
    orbitIndex m j ∈ (occupied h k).val ↔ j ≠ k := by
  simp [occupied]

theorem occupied_bijective (h : q+2 = 2*m+4) : Function.Bijective (occupied h) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j he
    by_contra hne
    have hj := (occupied_iff h j i).mpr hne
    rw [← he, occupied_iff] at hj
    exact hj rfl
  · rw [chargedWedgeIndex_card, show 2*(m+2) = q+2 by omega,
      ← Nat.choose_symm (show q+1 ≤ q+2 by omega),
      show q+2-(q+1)=1 by omega, Nat.choose_one_right]
    simp only [Level, Fintype.card_sum, Fintype.card_fin]
    omega

theorem image_unit {I J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    (e : I ≃ J) (f : (J → ℂ) ≃ₗ[ℂ] V) (k : I) :
    (((Pi.basisFun ℂ J).reindex e.symm).map f) k = f (Pi.single (e k) 1) := by
  rw [Basis.map_apply, Basis.reindex_apply, Pi.basisFun_apply, Equiv.symm_symm]

def wedgeBasis (h : q+2 = 2*m+4) : Basis (Level m) ℂ (Exterior m (q+1)) :=
  ((Pi.basisFun ℂ (chargedWedgeIndex (m+2) (q+1))).reindex
    (Equiv.ofBijective _ (occupied_bijective h)).symm).map
      ((chargedLiteralExteriorTensorEquiv m (q+1)).trans (inLevels m (q+1)))

theorem wedgeBasis_apply (h : q+2 = 2*m+4) (k : Level m) :
    wedgeBasis h k = slater (occupied h k) := by
  exact (image_unit (Equiv.ofBijective _ (occupied_bijective h))
    ((chargedLiteralExteriorTensorEquiv m (q+1)).trans (inLevels m (q+1))) k).trans
      (congrArg (inLevels m (q+1)) (unit_wedge (occupied h k)))

end
end FQHEResearch.StaticD02
