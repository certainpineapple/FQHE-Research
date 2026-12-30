import FQHEResearch.ChargedB06Grades
import FQHEResearch.ChargedB06Counts
import FQHEResearch.JainA09Multiplicity

/-! B.4 and B.31 use the same two-shell sector. Its physical
representatives belong to the original kernel, and the sector is
invariant under all three spherical angular momentum operators. -/

open Module
namespace FQHEResearch.ChargedB06.Shell
open JainA02PhysicalHilbert JainA02FluxOperators JainA02FluxBasis
open JainA09Invariant JainA05RankStability.Exterior JainA05LocalRows
open Exciton (ordinary polynomial)

variable {p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

noncomputable abbrev cf (p : ℕ) := Exciton.sector p 3 7

theorem cf_le (hp : 1 ≤ p) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    cf p ≤ eight p g g6 :=
  (Exciton.sector_in_admitted hp (by decide)).trans
    (SingleHole.admitted_le hp (by decide) hg hg6)

theorem cf_invariant (hp : 1 ≤ p) : Invariant Finset.univ (cf p) := by
  have h := Exciton.physical_stable _ (Exciton.ordinary_axis (q:=7) (m:=3) hp (by decide))
  exact ⟨h.1,h.2.1,h.2.2⟩

theorem cf_image (hp : 1 ≤ p) :
    (cf p).map (polynomial 7 (p*7+3)) = ordinary p 3 7 := by
  refine le_antisymm (Submodule.map_comap_le _ _) ?_
  intro v hv
  let w : FluxSpace 7 (p*7+3) := ⟨v,Exciton.ordinary_flux hp (by decide) hv⟩
  have he : polynomial _ _ (physicalEquiv _ _ w) = v := Exciton.polynomial_eq w
  exact ⟨_,Submodule.mem_comap.mpr (he.symm ▸ hv),he⟩

theorem ordinary_image (p : ℕ) :
    ordinary p 3 7 = LinearMap.range (chargedPowerActualLinear p 3 7) := by
  let z := ((((p*7+3:ℕ):ℂ)+2)^8)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (pow_ne_zero _ (by
    exact_mod_cast (show p*7+3+2 ≠ 0 by omega)))
  let L := chargedPowerLiteralProjection p 3 7
  change LinearMap.range L = LinearMap.range (z • L)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ((LinearMap.range (z • L)).smul_mem_iff hz).mp ⟨x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact (LinearMap.range L).smul_mem z ⟨x,rfl⟩

theorem cf_dimension (hp : 1 ≤ p) : finrank ℂ (cf p) = 45 := by
  rw [(Submodule.equivMapOfInjective _ (Exciton.polynomial_injective _ _) (cf p)).finrank_eq,
    cf_image hp,ordinary_image,image_dimension _ hp]

theorem projected_span (hp : 1 ≤ p) :
    Submodule.span ℂ (Set.range (projected p 0)) = ordinary p 3 7 := by
  rw [ordinary_image]
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨wedge 0 s, chargedPowerActualLinear_eq _ _ _ _⟩
  · rw [finrank_span_eq_card (projected_independent p hp _),
      image_dimension p hp, capacities.2.2.2]

theorem projected_z (hp : 1 ≤ p) (s : Holes) :
    zLinear (p*7+3) Finset.univ (projected p 0 s) = (weight s:ℂ) • projected p 0 s := by
  let R := Exciton.rows (m:=3) (q:=7) hp (by decide) (matrix 0 s)
  have he : projected p 0 s = ((((p*7+3:ℕ):ℂ)+2)^8)⁻¹ • localDet p R := by
    rw [projected,← chargedPowerActualLinear_eq,chargedPowerActualLinear,LinearMap.smul_apply]
    exact congrArg (_ • ·) (Exciton.project_wedge hp (show 3+4 ≤ 7+1 by decide) (matrix 0 s))
  rw [he,map_smul,smul_comm (weight s:ℂ)]
  apply congrArg (_ • ·)
  have ht := congrArg (Int.cast : ℤ → ℂ) (grade_total s)
  push_cast at ht
  change MvPolynomial.C (((Finset.univ : Finset (Fin 8)).card*(p*7+3):ℕ):ℂ) * localDet p R -
    MvPolynomial.C 2 * JainA02OriginalSinglet.globalEuler (localDet p R) = _
  rw [localDet_Euler p R _ (grade_rows hp s),Finset.card_univ,Fintype.card_fin,
    MvPolynomial.smul_eq_C_mul,← mul_assoc,← sub_mul,← map_mul,← map_sub]
  congr 2
  norm_num [Nat.choose]
  linear_combination ht

end FQHEResearch.ChargedB06.Shell
