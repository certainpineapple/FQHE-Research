import FQHEResearch.ChargedB05Band

namespace FQHEResearch.Exciton
open JainA02PhysicalHilbert JainA02FluxOperators JainA02LadderAlgebra
open JainA02UnitaryHighestSpan JainA09Invariant JainA09Pole

variable {p m q J : ℕ} {x : H q (p*q+m)}

/-- A highest vector orthogonal to the top is orthogonal to every
lowered vector by adjointness, hence to the entire multiplet. -/
private theorem top_orthogonal (y : H q (p*q+m)) (hy : y ∈ band p m J x)
    (hr : up q (p*q+m) y = 0) (ho : @inner ℂ _ _ x y = 0) : y = 0 := by
  have h : y ∈ (band p m J x)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨i,hi⟩,rfl⟩ := hv
      cases i with
      | zero => exact ho
      | succ i =>
        change @inner ℂ _ _ (transport (lowerFlux Finset.univ)
          (descent (down q (p*q+m)) i x)) y = 0
        rw [←transport_raise_adjoint,show transport (raiseFlux Finset.univ) y = 0 from hr,
          inner_zero_right]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
    | smul a v _ hv => rw [inner_smul_left,hv,mul_zero]
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h y hy)

theorem Peak.band_irreducible (hx : Peak p m J x) (V : Submodule ℂ (H q (p*q+m)))
    (h : V ≤ band p m J x) (hV : Invariant Finset.univ V) :
    V = ⊥ ∨ V = band p m J x := by
  by_cases ht : x ∈ V
  · exact Or.inr (le_antisymm h (band_le hV.lower ht))
  left
  apply eq_bot_iff.mpr
  apply invariant_induction hV
  intro f k hf hv hr _ r
  let y := physicalEquiv _ _ f
  have hy : up q (p*q+m) y = 0 := by rw [up]; simp [y,transport_apply,hr]
  let c := @inner ℂ _ _ x y / @inner ℂ _ _ x x
  have hc : y - c • x = 0 := by
    apply top_orthogonal (y - c • x) (Submodule.sub_mem _ (h hv)
      (Submodule.smul_mem _ c (band_mem x 0 (Nat.zero_le J))))
    · rw [map_sub,map_smul,hx.raise,smul_zero,hy,sub_zero]
    · rw [inner_sub_right,inner_smul_right]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ((inner_self_ne_zero (𝕜:=ℂ)).mpr hx.ne)).symm
  have hn : c ≠ 0 := by
    intro he
    rw [he,zero_smul,sub_zero] at hc
    exact hf ((map_eq_zero_iff _ (physicalEquiv _ _).injective).mp hc)
  exact False.elim (ht ((Submodule.smul_mem_iff _ hn).mp
    (show c • x ∈ V by rw [←sub_eq_zero.mp hc]; exact hv)))

end FQHEResearch.Exciton
