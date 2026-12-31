import FQHEResearch.JainA01CommonZeroLine
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! JK02: the actual finite-dimensional A02 electronic span extends
to every complex parameter by evaluating the already proved dual
polynomial section. No independent curve or abstract physical metric. -/
open Polynomial
namespace FQHEResearch.JainJK02Curve
open JainA02ActualCurve JainA02OriginalEq4 JainA02OriginalEq13
open JainA01CommonZeroLine JainCuspNormal

noncomputable def evalAt (k p : ℕ) (hp : 0<p) (t : ℂ) :
    (W k p→ₗ[ℂ]ℂ)→ₗ[ℂ]ℂ where
  toFun L := (original_Eq4_equiv k p hp L).val.eval t
  map_add' L K := by
    change (original_Eq4_equiv k p hp (L+K)).val.eval t = _
    rw [map_add]
    simp only [Submodule.coe_add, Polynomial.eval_add]
  map_smul' c L := by
    rw [map_smul]
    change (c • (original_Eq4_equiv k p hp L).val).eval t =
      c • ((original_Eq4_equiv k p hp L).val.eval t)
    simp [Algebra.smul_def]

noncomputable def curveState (k p : ℕ) (hp : 0<p) (t : ℂ) : W k p := by
  letI : FiniteDimensional ℂ (W k p) := Module.finite_of_finrank_pos
    (by rw [(original_W_eq_Z k p hp).2.1]; omega)
  exact (Module.evalEquiv ℂ (W k p)).symm (evalAt k p hp t)

theorem curveState_value (k p : ℕ) (hp : 0<p) (t : ℂ)
    (L : W k p→ₗ[ℂ]ℂ) :
    L (curveState k p hp t) = (original_Eq4_equiv k p hp L).val.eval t := by
  letI : FiniteDimensional ℂ (W k p) := Module.finite_of_finrank_pos
    (by rw [(original_W_eq_Z k p hp).2.1]; omega)
  unfold curveState
  exact Module.apply_evalEquiv_symm_apply ℂ (W k p) L (evalAt k p hp t)

theorem curveState_sample (k p : ℕ) (hp : 0<p) (q : ℕ) :
    curveState k p hp (physicalParameter q)=stateVec k p q := by
  apply Subtype.ext
  ext d
  have h := curveState_value k p hp (physicalParameter q) (coeffDual k p d)
  rw [original_Eq4_eval] at h
  exact h

theorem curveState_root (k p : ℕ) (hp : 0<p) (t : ℂ) :
    rootProbe k p (curveState k p hp t)=t^2 := by
  rw [curveState_value]
  have h : (original_Eq4_equiv k p hp (rootProbe k p)).val =
      (Polynomial.X:ℂ[X])^2 := by
    apply section_unique_values
    intro q
    rw [original_Eq4_eval,rootProbe_value k p q hp,eval_pow,eval_X]
  rw [h,eval_pow,eval_X]

theorem curveState_ne (k p : ℕ) (hp : 0<p) {t : ℂ} (ht : t≠0) :
    curveState k p hp t≠0 := by
  intro h
  have he := curveState_root k p hp t
  rw [h,map_zero] at he
  exact (pow_ne_zero _ ht) he.symm

noncomputable def arcSpan (k p : ℕ) (hp : 0<p) : Submodule ℂ (CPoly (k+3)) :=
  Submodule.span ℂ {f | ∃ t : ℝ, 3≤t ∧ t≤4 ∧ f=(curveState k p hp t).val}

theorem arcSpan_eq_W (k p : ℕ) (hp : 0<p) : arcSpan k p hp = W k p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,_,_,rfl⟩
    exact (curveState k p hp t).prop
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    apply Submodule.subset_span
    let t : ℝ := 3+1/((q:ℝ)+1)
    have ht : (t:ℂ)=physicalParameter q := by
      simp [t,physicalParameter,Complex.ofReal_add,Complex.ofReal_div]
    have hq : 0 < (q:ℝ)+1 := by positivity
    have hlo : 3≤t := by dsimp [t]; linarith [one_div_pos.mpr hq]
    have hhi : t≤4 := by
      dsimp [t]
      have he : (1:ℝ)/((q:ℝ)+1)≤1 := (div_le_iff₀ hq).mpr (by simp)
      linarith
    refine ⟨t,hlo,hhi,?_⟩
    rw [ht,curveState_sample]
    rfl

/-- For later binding the literal matching expression: any polynomial
W-valued family agreeing at all positive native q is uniquely this
curve. The polynomial premise must be proved for the matching formula. -/
theorem curve_unique_of_polynomial (k p : ℕ) (hp : 0<p)
    (F : ℂ→W k p)
    (hpoly : ∀ L : W k p→ₗ[ℂ]ℂ, ∃ P : Polynomial ℂ, ∀ t, L (F t)=P.eval t)
    (hs : ∀ q, F (physicalParameter q)=stateVec k p q) :
    F=curveState k p hp := by
  funext t
  apply Subtype.ext
  ext d
  let L := coeffDual k p d
  obtain ⟨P,hP⟩ := hpoly L
  have he : P=(original_Eq4_equiv k p hp L).val := by
    apply section_unique_values
    intro q
    rw [← hP,hs,original_Eq4_eval]
  change L (F t)=L (curveState k p hp t)
  rw [hP,he,curveState_value]

end FQHEResearch.JainJK02Curve
