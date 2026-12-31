import FQHEResearch.ChargedB09Physical

/-! Fermionic highest weights on the sphere at electron flux 17.
Their chart image remembers every physical coefficient. -/

open MvPolynomial Module
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02FluxBasis JainA02GlobalRaise JainA02OriginalSinglet
open JainA02PhysicalHilbert JainA08Occupation ChargedB06
open Exciton (polynomial polynomial_injective polynomial_eq)

noncomputable section

abbrev ambient : Submodule ℂ (H 7 17) := JainA05Eigenspace.sector 2 0 0

def flat (d : ℕ) := (peaks ambient d).map (polynomial 7 17)

instance (d : ℕ) : FiniteDimensional ℂ (flat d) := by
  unfold flat
  infer_instance

theorem flat_iff {d : ℕ} {v : P 7} :
    v ∈ flat d ↔ v ∈ FluxSpace 7 17 ∧ Statistics 2 v ∧
      globalRaise v = 0 ∧ globalEuler v = C (d : ℂ)*v := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,rfl⟩ := (physicalEquiv 7 17).surjective y
    change physicalEquiv 7 17 w ∈ peaks ambient d at hy
    rw [peak_mem,ambient,JainA05Eigenspace.sector_mem] at hy
    rw [polynomial_eq]
    exact ⟨w.property,hy.1.2,hy.2⟩
  · rintro ⟨hf,hs,hr,he⟩
    let w : FluxSpace 7 17 := ⟨v,hf⟩
    refine ⟨physicalEquiv _ _ w,?_,polynomial_eq w⟩
    change physicalEquiv 7 17 w ∈ peaks ambient d
    rw [peak_mem,ambient,JainA05Eigenspace.sector_mem]
    exact ⟨⟨by simp,hs⟩,hr,he⟩

theorem peak_chart (U : Submodule ℂ (H 7 17)) (hu : U ≤ ambient) (d : ℕ) :
    (peaks U d).map (polynomial 7 17) = flat d ⊓ U.map (polynomial 7 17) := by
  ext x
  constructor
  · rintro ⟨u,⟨h,h'⟩,rfl⟩
    exact ⟨⟨u,⟨hu h,h'⟩,rfl⟩,⟨u,h,rfl⟩⟩
  · rintro ⟨⟨u,⟨_,h⟩,rfl⟩,v,hv,he⟩
    obtain rfl := polynomial_injective 7 17 he
    exact ⟨_,⟨hv,h⟩,rfl⟩

theorem peak_size (l : ℕ) (hl : l ≤ 4) :
    finrank ℂ (flat (68-l) ⊓ full : Submodule ℂ (P 7)) =
      finrank ℂ (ChargedB06.sector 8 10 (40-l) 2) := by
  let U := eight 2 (fun _ => 1) 1
  have hu : U ≤ ambient := by
    intro y hy
    obtain ⟨w,rfl⟩ := (physicalEquiv 7 17).surjective y
    rw [ambient,JainA05Eigenspace.sector_mem]
    exact ⟨by simp,(JainA05Eigenspace.sector_mem _ _ _ _ |>.mp hy).2⟩
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (fun _ : ℕ => (1:ℝ)) j :=
    fun _ _ _ => zero_lt_one
  rw [← physical_kernel hg zero_lt_one, ← peak_chart U hu,
    ← (Submodule.equivMapOfInjective _ (polynomial_injective 7 17) _).finrank_eq]
  exact eight_spin (p:=2) (by decide) hg zero_lt_one l hl

end
end FQHEResearch.ChargedB09.Electronic
