import FQHEResearch.JainA05RankStabilityInternalSpan
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Paper I, §11. Actual monomial slices in a chosen split of the
particle labels. Clearing all exterior variables preserves their
span, including the additional coefficients of value zero. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

abbrev Nested (q r : ℕ) := MvPolynomial (Fin (q+1)) (P r)
abbrev Exp (q : ℕ) := Fin (q+1) →₀ ℕ

variable {q r N n p : ℕ} {M : Type*} [Fintype M]

noncomputable def separate (e : Fin (N+1) ≃ Fin (q+1) ⊕ Fin (r+1)) (F : P N) :
    Nested q r :=
  sumAlgEquiv ℂ (Fin (q+1)) (Fin (r+1)) (rename e F)

noncomputable def slice (t : ℕ) (G : Nested q r) (d : Exp q) : P r :=
  homogeneousComponent t (coeff d G)

/-- External multiplication by ∏ wᵢ^L, before extracting the coefficient. -/
noncomputable def clear (L : ℕ) (G : Nested q r) : Nested q r :=
  monomial (Finsupp.equivFunOnFinite.symm (fun _ => L)) 1 * G

theorem clear_span (L t : ℕ) (G : Nested q r) :
    Submodule.span ℂ (Set.range (slice t (clear L G))) =
      Submodule.span ℂ (Set.range (slice t G)) := by
  let k : Exp q := Finsupp.equivFunOnFinite.symm (fun _ => L)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨d,rfl⟩
    change homogeneousComponent t (coeff d (monomial k 1 * G)) ∈
      Submodule.span ℂ (Set.range (slice t G))
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]
      exact Submodule.subset_span ⟨d-k,rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨d,rfl⟩
    exact ⟨k+d, by simp only [k, slice, clear, coeff_monomial_mul, one_mul]⟩

/-- Comparing the cleared, degree-t output of the differential
expansion with the original polynomial is a separate identity.
It allows one nonzero global constant for the wedge orientation
and projection normalization. -/
def TensorExpansion (p t L : ℕ) (G : Nested q r) (parts : M → List ℕ+) (n : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ d, slice t (clear L G) d =
    c • measured q p (r+1) L parts (internal n r p t) d

theorem slice_span_of_expansion (t L : ℕ) (hp : 1 ≤ p)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1)
    (hn : (p+1)*(r+1) + L + 2 ≤ n) (hq : q+1+(r+1) = 2*n)
    (G : Nested q r) (parts : M → List ℕ+) (he : TensorExpansion p t L G parts n) :
    Submodule.span ℂ (Set.range (slice t G)) = Ugrade r p t := by
  obtain ⟨c,hc,he⟩ := he
  rw [← clear_span L t]
  let A := measured q p (r+1) L parts (internal n r p t)
  calc
    _ = Submodule.span ℂ (Set.range A) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨d,rfl⟩
        rw [he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d,rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨d,rfl⟩
        have hm : slice t (clear L G) d ∈ Submodule.span ℂ (Set.range (slice t (clear L G))) :=
          Submodule.subset_span ⟨d,rfl⟩
        rw [he] at hm
        have h := Submodule.smul_mem _ c⁻¹ hm
        rw [inv_smul_smul₀ hc] at h
        exact h
    _ = _ := by
      rw [show A = _ from rfl,
        measured_span (r+1) t L hp hL hn hq parts _ (internal_card p t) (internal_grade p t)]
      exact internal_span hp t (by omega)

end FQHEResearch.JainA05RankStability.Exterior
