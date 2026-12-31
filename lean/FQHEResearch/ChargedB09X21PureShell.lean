import FQHEResearch.ChargedB09X21Quotient

/-! Literal pure Landau-level saturation at three, not merely saturation
of the depth-three conjugate polynomial cutoff. This is needed because
shellCut_eq_cut is only established through depth two. -/
namespace FQHEResearch.ChargedB09
open Module Promotion ChargedB06 JainA02PhysicalHilbert
open Exciton (polynomial polynomial_injective)

noncomputable section

private theorem submodule_eq_of_rank_lower {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
    (U V : Submodule ℂ V₀) (hUV : U≤V)
    (hFinite : FiniteDimensional ℂ V)
    (hRank : finrank ℂ V ≤ finrank ℂ U) : U=V := by
  letI := hFinite
  exact Submodule.eq_of_le_of_finrank_eq hUV (le_antisymm (Submodule.finrank_mono hUV) hRank)

theorem pure_shell3_eq_unrestricted :
    (full ⊓ shellCut 1 3 : Submodule ℂ (Promotion.State 7)) = unrestricted 1 := by
  have hle : (full ⊓ shellCut 1 3 : Submodule ℂ (Promotion.State 7)) ≤ unrestricted 1 :=
    (inf_le_inf_left full (shellCut_le_cut 1 3 (by decide))).trans (stage_le 1 3)
  apply submodule_eq_of_rank_lower _ _ hle (level_finite 1 2 2 1)
  exact le_trans (le_of_eq single_dimensions_exact.2) pure_shell3_dimension_lower

private theorem same_chart_space {U V : Submodule ℂ (H 7 17)}
    (h : U.map (polynomial 7 17) = V.map (polynomial 7 17)) : U = V := by
  apply le_antisymm
  · intro x hx
    have hm : polynomial 7 17 x ∈ V.map (polynomial 7 17) := by
      rw [← h]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hm
    exact (polynomial_injective 7 17 he) ▸ hy
  · intro x hx
    have hm : polynomial 7 17 x ∈ U.map (polynomial 7 17) := by
      rw [h]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hm
    exact (polynomial_injective 7 17 he) ▸ hy

theorem X21Single_pure_shell3 : jointPhysical (shellCut 1 3) = X21Single := by
  apply same_chart_space
  change (jointPhysical (shellCut 1 3)).map (polynomial 7 17) =
    (jointPhysical (shellCut 1 14)).map (polynomial 7 17)
  rw [jointPhysical_chart,jointPhysical_chart,pure_shell3_eq_unrestricted,
    shellCut14_eq_unrestricted] <;> rfl

/-- Every allowed positive parent-Hamiltonian coupling gives the same
literal Hilbert kernel, so choosing unit couplings in X21 does not
specialize the physical conclusion. -/
theorem X21_positive_kernel {g : ℕ → ℝ} {g6 : ℝ}
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (h6 : 0 < g6) :
    eight 2 g g6 = X21Full := by
  apply same_chart_space
  change (eight 2 g g6).map (polynomial 7 17) =
    (eight 2 (fun _ => (1:ℝ)) 1).map (polynomial 7 17)
  rw [physical_kernel hg h6,physical_kernel (fun _ _ _ => zero_lt_one) zero_lt_one]

end
end FQHEResearch.ChargedB09
