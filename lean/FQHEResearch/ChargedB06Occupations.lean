import FQHEResearch.ChargedB06ShellBasis

/-! The three occupation counts hold after actual sphere projection.
The independent family of 45 vectors exhausts the image by B.4. -/

namespace FQHEResearch.ChargedB06.Shell

abbrev State := MvPolynomial (Fin 8) ℂ

noncomputable def branch {I : Type} (p : ℕ) (C : Lift) (e : I → Holes) :
    Submodule ℂ State :=
  Submodule.span ℂ (Set.range (projected p C ∘ e))

def upper : Upper → Holes := Sum.inl
def mixed : Mixed → Holes := fun j => Sum.inr (Sum.inl j)
def lower : Lower → Holes := fun j => Sum.inr (Sum.inr j)

theorem occupation_dimensions (p : ℕ) (hp : 1 ≤ p) (C : Lift) :
    Module.finrank ℂ (branch p C upper) = 15 ∧
    Module.finrank ℂ (branch p C mixed) = 24 ∧
    Module.finrank ℂ (branch p C lower) = 6 := by
  have hi := projected_independent p hp C
  exact ⟨(finrank_span_eq_card (hi.comp upper Sum.inl_injective)).trans capacities.1,
    (finrank_span_eq_card (hi.comp mixed (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)))).trans
      capacities.2.1,
    (finrank_span_eq_card (hi.comp lower (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)))).trans
      capacities.2.2.1⟩

theorem image_dimension (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (LinearMap.range (chargedPowerActualLinear p 3 7)) = 45 := by
  rw [chargedPowerActualLinear_finrank p 3 7 hp (by decide)]
  decide

theorem occupations_exhaust (p : ℕ) (hp : 1 ≤ p) (C : Lift) :
    branch p C upper ⊔ branch p C mixed ⊔ branch p C lower =
      LinearMap.range (chargedPowerActualLinear p 3 7) := by
  have he : branch p C upper ⊔ branch p C mixed ⊔ branch p C lower =
      Submodule.span ℂ (Set.range (projected p C)) := by
    unfold branch
    rw [← Submodule.span_union, ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
      · exact ⟨upper i,rfl⟩
      · exact ⟨mixed i,rfl⟩
      · exact ⟨lower i,rfl⟩
    · rintro ⟨i,rfl⟩
      rcases i with i|i|i
      · exact Or.inl (Or.inl ⟨i,rfl⟩)
      · exact Or.inl (Or.inr ⟨i,rfl⟩)
      · exact Or.inr ⟨i,rfl⟩
  rw [he]
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨wedge C i, chargedPowerActualLinear_eq _ _ _ _⟩
  · rw [finrank_span_eq_card (projected_independent p hp C),
      image_dimension p hp, capacities.2.2.2]

theorem lowest_image (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (LinearMap.range (chargedB02IntegralAll p 3)) = 15 := by
  have hh := chargedB02_QH_one_flux p 4 hp (by decide)
  exact hh.2.2.2.2

end FQHEResearch.ChargedB06.Shell
