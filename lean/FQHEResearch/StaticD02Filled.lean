import FQHEResearch.StaticD02Determinant
import FQHEResearch.StaticD02Rank

/-! The kernel is spanned by actual projected Slater determinants.
At a filled shell the projection of the unique full determinant is nonzero. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap Module
noncomputable section

variable {m n q p : ℕ}

def slaterBasis (m n : ℕ) : Basis (chargedWedgeIndex (m+2) n) ℂ (Exterior m n) :=
  (Pi.basisFun ℂ (chargedWedgeIndex (m+2) n)).map
    ((chargedLiteralExteriorTensorEquiv m n).trans (inLevels m n))

theorem slaterBasis_apply (I : chargedWedgeIndex (m+2) n) :
    slaterBasis m n I = slater I := by
  rw [slaterBasis, Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply, unit_wedge]
  rfl

theorem slater_span (m n : ℕ) :
    Submodule.span ℂ (Set.range (slater (m := m) (n := n))) = ⊤ := by
  rw [← show ⇑(slaterBasis m n) = slater from funext slaterBasis_apply, Basis.span_eq]

theorem slater_image {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Exterior m n →ₗ[ℂ] V) :
    Submodule.span ℂ (Set.range (f ∘ slater)) = range f := by
  rw [Set.range_comp, ← Submodule.map_span, slater_span, Submodule.map_top]

theorem projected_slater_span (p m q : ℕ) (hp : 1 ≤ p) :
    Submodule.span ℂ (Set.range (projected p m q ∘ slater)) = ker (S p (q+1) (p*q+m)) :=
  (slater_image (projected p m q)).trans (projected_kernel p m q hp).symm

theorem projected_slater_independent (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    LinearIndependent ℂ (projected p m q ∘ slater) := by
  rw [← show ⇑(slaterBasis m (q+1)) = slater from funext slaterBasis_apply]
  exact (slaterBasis m (q+1)).linearIndependent.map' (projected p m q)
    (ker_eq_bot.mpr (projected_injective p m q hp hm))

def filled (h : n = 2*m+4) : chargedWedgeIndex (m+2) n :=
  ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega⟩⟩

theorem filled_unique (h : n = 2*m+4) (I : chargedWedgeIndex (m+2) n) :
    I = filled h := by
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le (show I.val ⊆ (filled h).val from Finset.subset_univ _)
    (le_of_eq ((Finset.mem_powersetCard.mp (filled h).prop).2.trans
      (Finset.mem_powersetCard.mp I.prop).2.symm))

theorem filled_shell (hp : 1 ≤ p) (h : q+1 = 2*m+4) :
    projected p m q (slater (filled h)) ≠ 0 ∧
    ker (S p (q+1) (p*q+m)) = Submodule.span ℂ {projected p m q (slater (filled h))} := by
  refine ⟨(projected_slater_independent p m q hp (by omega)).ne_zero (filled h), ?_⟩
  rw [← projected_slater_span p m q hp]
  congr 1
  ext x
  exact ⟨fun ⟨I,he⟩ => he.symm.trans (congrArg (projected p m q ∘ slater) (filled_unique h I)),
    fun he => ⟨filled h, (Set.mem_singleton_iff.mp he).symm⟩⟩

end
end FQHEResearch.StaticD02
