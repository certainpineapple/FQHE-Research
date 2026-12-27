import FQHEResearch.JainA01Eq30Rank
import FQHEResearch.JainA01CommonZeroLine

open scoped BigOperators
namespace FQHEResearch.PairedH01
open Polynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCurveSectionBasis

/-- The affine chart is `some t`, with `none` the projective point [1:0]. -/
abbrev Parameter := Option ℂ

theorem finiteW (k p : ℕ) (hp : 0 < p) : FiniteDimensional ℂ (W k p) := by
  apply FiniteDimensional.of_finrank_pos
  rw [(original_W_eq_Z k p hp).2.1]
  omega

noncomputable def readParameter (d : ℕ) : Parameter → ℂ[X] →ₗ[ℂ] ℂ
  | none => lcoeff ℂ d
  | some t =>
    { toFun := fun f => f.eval t
      map_add' := fun _ _ => eval_add
      map_smul' := by
        intro c f
        change (c • f).eval t = c * f.eval t
        rw [Algebra.smul_def]
        change (C c * f).eval t = _
        rw [eval_mul, eval_C] }

/-- The section of an actual electronic functional, viewed in ℂ[X]. -/
noncomputable def sectionMap (k p : ℕ) (hp : 0 < p) :
    Module.Dual ℂ (W k p) →ₗ[ℂ] ℂ[X] :=
  (sectionSpace (k+3) ((k+4)/2)).subtype.comp (measuredLinear k p hp)

theorem section_eval (k p : ℕ) (hp : 0 < p) (L : Module.Dual ℂ (W k p)) (q : ℕ) :
    (sectionMap k p hp L).eval (physicalParameter q) = L (stateVec k p q) :=
  measuredSection_eval k p hp L q

/-- Y(t) from (K.3), including the leading vector at infinity. -/
noncomputable def regular (k p : ℕ) (hp : 0 < p) (t : Parameter) : W k p :=
  letI := finiteW k p hp
  (Module.evalEquiv ℂ (W k p)).symm ((readParameter ((k+4)/2) t).comp (sectionMap k p hp))

theorem regular_apply (k p : ℕ) (hp : 0 < p) (t : Parameter) (L : Module.Dual ℂ (W k p)) :
    L (regular k p hp t) = readParameter ((k+4)/2) t (sectionMap k p hp L) := by
  letI := finiteW k p hp
  exact congrArg (fun D : Module.Dual ℂ (Module.Dual ℂ (W k p)) => D L)
    ((Module.evalEquiv ℂ (W k p)).apply_symm_apply
      ((readParameter ((k+4)/2) t).comp (sectionMap k p hp)))

theorem regular_sample (k p : ℕ) (hp : 0 < p) (q : ℕ) :
    regular k p hp (some (physicalParameter q)) = stateVec k p q := by
  letI := finiteW k p hp
  apply (Module.evalEquiv ℂ (W k p)).injective
  apply LinearMap.ext
  intro L
  change L (regular k p hp _) = L (stateVec k p q)
  rw [regular_apply]
  exact section_eval _ _ _ L q

theorem realize (k p : ℕ) (hp : 0 < p) (f : ℂ[X]) (hf : V (k+3) ((k+4)/2) f) :
    ∃ L : Module.Dual ℂ (W k p), sectionMap k p hp L = f := by
  obtain ⟨L,hL⟩ := measuredLinear_surjective k p hp ⟨f,hf⟩
  exact ⟨L,congrArg Subtype.val hL⟩

theorem power_section (n d j : ℕ) (hl : 2 ≤ j) (hu : j ≤ d) :
    V n d (X^j) := by
  refine ⟨by rwa [natDegree_X_pow], ?_⟩
  simp [coeff_X_pow, show 1 ≠ j by omega, show 0 ≠ j by omega]

theorem regular_ne (k p : ℕ) (hp : 0 < p) (t : Parameter) :
    regular k p hp t ≠ 0 := by
  intro hz
  have kill (f : ℂ[X]) (hf : V (k+3) ((k+4)/2) f) :
      readParameter ((k+4)/2) t f = 0 := by
    obtain ⟨L,rfl⟩ := realize k p hp f hf
    rw [← regular_apply, hz, map_zero]
  cases t with
  | none =>
    have h := kill _ (power_section _ _ ((k+4)/2) (by omega) le_rfl)
    change (X^((k+4)/2) : ℂ[X]).coeff ((k+4)/2) = 0 at h
    simp at h
  | some t =>
    have h := kill _ (power_section _ _ 2 le_rfl (by omega))
    change (X^2 : ℂ[X]).eval t = 0 at h
    rw [eval_pow, eval_X] at h
    have ht := pow_eq_zero h
    subst t
    have hc := kill _ (cuspProbe_V _ _ (by omega))
    change (cuspProbe (k+3)).eval 0 = 0 at hc
    exact cuspProbe_nonzero _ ((coeff_zero_eq_eval_zero _).trans hc)

end FQHEResearch.PairedH01
