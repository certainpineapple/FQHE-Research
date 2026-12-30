import FQHEResearch.JainA07EigenMass

/-! The positive trace comparison for a subspace with the inner product
inherited from a finite-dimensional complex Hilbert space. -/

namespace FQHEResearch.JainA07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (V : Submodule ℂ E)
  (T : V →ₗ[ℂ] V) (hT : ∀ x y, @inner ℂ _ _ (T x) y = @inner ℂ _ _ x (T y))

noncomputable def restrictedSpectrum : Multiset ℝ :=
  positiveSpectrum (E := ↥V) T hT

theorem restricted_gap (S : V →ₗ[ℂ] V)
    (hS : ∀ x y, @inner ℂ _ _ (S x) y = @inner ℂ _ _ x (S y))
    (hp : ∀ x, 0 ≤ (@inner ℂ _ _ x (T x)).re) (hs : ∀ x, 0 ≤ (@inner ℂ _ _ x (S x)).re)
    (hlt : ∀ B : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∑ i, (@inner ℂ _ _ (B i) (T (B i))).re < ∑ i, (@inner ℂ _ _ (B i) (S (B i))).re) :
    (restrictedSpectrum V T hT).sum < (restrictedSpectrum V S hS).sum :=
  trace_to_spectrum (E := ↥V) T hT S hS hp hs hlt

end FQHEResearch.JainA07
