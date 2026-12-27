import FQHEResearch.JainA05ProbeWindow
import FQHEResearch.JainA05Eigenspace
import FQHEResearch.JainA10SeparationOperator

/-! Paper I, §8. Uniform interactions in the physical Hilbert space.
The restriction to a labelled subset uses the same matrix in every
spectator coefficient. Only input states with the physical character
are tested. No positivity or Hermiticity is required. -/

namespace FQHEResearch.JainA05Uniform
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA02FluxBasis
open JainA05RankStability.Exterior JainA05Detector JainA05LocalAction
open JainA05BodySum JainA05Cutoff JainA05ProbeTerms JainA05CoefficientDegree
open JainA10Separation JainA08Occupation

variable {n M p r T : ℕ}

abbrev Blocks (M : ℕ) := ∀ j, Operator j M

noncomputable def wave (n M : ℕ) : H n M →ₗ[ℂ] P n :=
  (FluxSpace n M).subtype.comp (physicalEquiv n M).symm.toLinearMap

theorem wave_injective (n M : ℕ) : Function.Injective (wave n M) :=
  Subtype.val_injective.comp (physicalEquiv n M).symm.injective

@[simp] theorem wave_physical (f : FluxSpace n M) :
    wave n M (physicalEquiv _ _ f) = f.val :=
  congrArg Subtype.val ((physicalEquiv _ _).symm_apply_apply f)

noncomputable def restrictFlux {u j : ℕ} (e : Split n u j) (d : Exp u)
    (f : FluxSpace n M) : FluxSpace j M :=
  ⟨coefficient e d f.val,coefficient_flux e d f⟩

/-- Orders 2 through r. The order of the matrix A j is j+1.
The same A j acts for every split and every external monomial. -/
structure Uniform (p r T : ℕ) (B : Terms n M) (A : Blocks M) : Prop where
  rotational : ∀ j, 1 ≤ j → j+1 ≤ r → Rotational (A j)
  cutoff : ∀ j, 1 ≤ j → j+1 ≤ r → Truncated Finset.univ T (transport (A j))
  local_action : ∀ {u j : ℕ} (e : Split n u j), 1 ≤ j → j+1 ≤ r →
    ∀ f : FluxSpace n M, Statistics p f.val → ∀ d,
    coefficient e d (wave n M (B (insideSet e) (physicalEquiv _ _ f))) =
      (A j (restrictFlux e d f)).val

variable {B : Terms n M} {A : Blocks M}

theorem Uniform.mono {s : ℕ} (ha : Uniform p r T B A) (hs : s ≤ r) :
    Uniform p s T B A where
  rotational j hj hr := ha.rotational j hj (hr.trans hs)
  cutoff j hj hr := ha.cutoff j hj (hr.trans hs)
  local_action e hj hr := ha.local_action e hj (hr.trans hs)

/-- Lifting beyond the cap is a linear extension, with no assumption on
how the matrix acts on inaccessible polynomials. -/
theorem prolong (A : Blocks M) :
    ∃ h : ∀ j, Action j, ∀ j (f : FluxSpace j M), h j f.val = (A j f).val := by
  have he (j : ℕ) := LinearMap.exists_extend (p := FluxSpace j M)
    ((FluxSpace j M).subtype.comp (A j))
  choose h hh using he
  exact ⟨h,fun j f => DFunLike.congr_fun (hh j) f⟩

theorem Uniform.on_state (ha : Uniform p r T B A) (f : FluxSpace n M)
    (hf : Statistics p f.val) {h : ∀ j, Action j}
    (he : ∀ j (v : FluxSpace j M), h j v.val = (A j v).val) :
    OnState r h f.val (fun S => wave n M (B S (physicalEquiv _ _ f))) := by
  intro u j e hj hr
  apply coefficient_ext e
  intro d
  rw [ha.local_action e hj hr f hf,extend_acts e (h j) d f.val]
  exact (he j (restrictFlux e d f)).symm

end FQHEResearch.JainA05Uniform
