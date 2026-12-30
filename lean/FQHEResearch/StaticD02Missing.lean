import FQHEResearch.StaticD02Occupied

/-! Images of the lower- and upper-hole families under an injective linear map. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Module

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def lowerHoles (v : Level m → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (v ∘ Sum.inl))

def upperHoles (v : Level m → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (v ∘ Sum.inr))

theorem hole_split (v : Level m → V) (hv : LinearIndependent ℂ v) :
    Disjoint (lowerHoles v) (upperHoles v) ∧
    lowerHoles v ⊔ upperHoles v = Submodule.span ℂ (Set.range v) := by
  rw [lowerHoles, upperHoles, Set.range_comp, Set.range_comp]
  refine ⟨hv.disjoint_span_image Set.isCompl_range_inl_range_inr.disjoint, ?_⟩
  rw [← Submodule.span_union, ← Set.image_union, Set.range_inl_union_range_inr,
    Set.image_univ]

theorem hole_ranks (v : Level m → V) (hv : LinearIndependent ℂ v) :
    finrank ℂ (lowerHoles v) = m+1 ∧ finrank ℂ (upperHoles v) = m+3 := by
  constructor
  · exact (finrank_span_eq_card (hv.comp Sum.inl Sum.inl_injective)).trans
      (Fintype.card_fin _)
  · exact (finrank_span_eq_card (hv.comp Sum.inr Sum.inr_injective)).trans
      (Fintype.card_fin _)

theorem image_span (b : Basis (Level m) ℂ U) (f : U →ₗ[ℂ] V) :
    Submodule.span ℂ (Set.range (f ∘ b)) = range f := by
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

end
end FQHEResearch.StaticD02
