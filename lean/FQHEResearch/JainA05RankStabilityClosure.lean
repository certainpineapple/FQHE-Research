import FQHEResearch.JainA05RankStabilityRestriction

/-! Paper I, §§9–11. Forward inclusion of the slice lemma.
Every monomial coefficient of a global U polynomial is local U,
as is its projection to any internal total degree. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05Closure JainA02RelativeIdeal

variable {N q r p : ℕ}

theorem coefficient_U (e : Split N q r) (d : Exp q) (hp : 1 ≤ p) {F : P N}
    (hF : F ∈ U N p) : coefficient e d F ∈ U r p := by
  obtain ⟨hstat,hspan⟩ := (U_iff hp).mp hF
  refine (U_iff hp).mpr ⟨coefficient_statistics e d hstat, ?_⟩
  exact rowSpan_coefficient e d _ _ (rename_delta_dvd (inIdx_inj e) p) hspan

theorem component_U (t : ℕ) (hp : 1 ≤ p) {G : P r} (hG : G ∈ U r p) :
    homogeneousComponent t G ∈ Ugrade r p t := by
  have h : U r p ≤ (Ugrade r p t).comap (homogeneousComponent t) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨R,rfl⟩
    apply localDet_ordinary_span hp R
    intro b
    exact localDet_component_mem p t _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i))
  exact h hG

theorem slice_U (e : Split N q r) (d : Exp q) (t : ℕ) (hp : 1 ≤ p)
    {F : P N} (hF : F ∈ U N p) : slice t (separate e F) d ∈ Ugrade r p t :=
  component_U t hp (coefficient_U e d hp hF)

theorem slice_span_le (e : Split N q r) (t : ℕ) (hp : 1 ≤ p) {F : P N} (hF : F ∈ U N p) :
    Submodule.span ℂ (Set.range (slice t (separate e F))) ≤ Ugrade r p t := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,rfl⟩
  exact slice_U e d t hp hF

end FQHEResearch.JainA05RankStability.Exterior
