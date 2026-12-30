import FQHEResearch.ChargedB06Corners

/-! A polynomial form of B.29, with a linear equivalence to the
coefficient solutions. This counts the entire polynomial space subject
to these tests, including all four corner coefficients on each slice. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis

variable {n f D p : ℕ}

noncomputable def residual (n f D p : ℕ) : Submodule ℂ (P (n+5)) :=
  (sector (n+6) f D p).map (chart (n+5) f)

theorem residual_iff (hn : n+6 < 16) (v : P (n+5)) :
    v ∈ residual n f D p ↔ Leading f D v ∧ TestAll p f D v := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨to_chart hn hc.1, (sector_iff hn hc.1).mp hc⟩
  · rintro ⟨hv,ht⟩
    obtain ⟨c,hc,rfl⟩ := from_chart hn hv
    exact ⟨c,(sector_iff hn hc).mpr ht,rfl⟩

theorem residual_flux : residual n f D p ≤ FluxSpace (n+5) f := by
  rintro _ ⟨c,_,rfl⟩
  exact chart_flux c

noncomputable def residualEquiv (hn : n+6 < 16) :
    sector (n+6) f D p ≃ₗ[ℂ] residual n f D p :=
  LinearEquiv.ofBijective
    (((chart (n+5) f).comp (sector (n+6) f D p).subtype).codRestrict
      (residual n f D p) (fun c => ⟨c.val,c.property,rfl⟩)) (by
    constructor
    · intro c e he
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hz : c.val-e.val ∈ sector (n+6) f D p := Submodule.sub_mem _ c.property e.property
      apply chart_injective hz.1.1 hn
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun x : residual n f D p => x.val) he
    · rintro ⟨v,c,hc,rfl⟩
      exact ⟨⟨c,hc⟩,rfl⟩)

theorem residual_dimension (hn : n+6 < 16) :
    Module.finrank ℂ (residual n f D p) = Module.finrank ℂ (sector (n+6) f D p) :=
  (residualEquiv hn).finrank_eq.symm

end FQHEResearch.ChargedB06
