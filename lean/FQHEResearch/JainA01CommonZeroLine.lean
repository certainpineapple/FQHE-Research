import FQHEResearch.JainA01OriginalEq30

open scoped BigOperators
namespace FQHEResearch.JainA01CommonZeroLine
open FQHEResearch.JainA01OriginalEq30
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspSections
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainA04Original

noncomputable def evDual (k p : ℕ) (x : W k p) : (W k p→ₗ[ℂ]ℂ)→ₗ[ℂ]ℂ where
  toFun L:=L x
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

/-- Exact pullback of Eq30: if x annihilates all actual physical
spectator conditions, every linear functional vanishing on the
target normalized state also vanishes on x. -/
theorem all_target_annihilators (k p : ℕ) (hp : 0<p) (x : W k p)
    (hx : ∀ m : Block (k+3) false→ℕ, targetMeasure k p m x=0)
    (L : W k p→ₗ[ℂ]ℂ) (hL : L (stateVec k p (p-1))=0) : L x=0 := by
  let E:=original_Eq4_equiv k p hp
  let I:=(evDual k p x).comp E.symm.toLinearMap
  let S:=(LinearMap.ker I).map (sectionSpace (k+3) ((k+4)/2)).subtype
  have hle : physicalSectionSpan k p hp≤S := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨m,rfl⟩:=hf
    refine ⟨E (targetMeasure k p m),?_,rfl⟩
    change I (E (targetMeasure k p m))=0
    change E.symm (E (targetMeasure k p m)) x=0
    rw [LinearEquiv.symm_apply_apply]
    exact hx m
  have ht : target (k+3) ((k+4)/2) (physicalParameter (p-1)) (E L).val := by
    refine ⟨(E L).prop,?_⟩
    rw [show (E L).val.eval (physicalParameter (p-1))=L (stateVec k p (p-1)) from
      original_Eq4_eval k p hp L (p-1),hL]
  have hm : (E L).val∈S := hle (by rw [original_Eq30]; exact ht)
  obtain ⟨g,hg,he⟩:=hm
  have he' : g=E L:=Subtype.ext he
  change I g=0 at hg
  rw [he'] at hg
  change E.symm (E L) x=0 at hg
  rwa [LinearEquiv.symm_apply_apply] at hg

noncomputable def rootProbe (k p : ℕ) : W k p→ₗ[ℂ]ℂ :=
  let w:=probeWord 0 k
  let hw : w.length=k+1:=by rw [probeWord_length]; omega
  (rdLinear (k+1) p (extendWord (wordOfList w hw))).comp (W k p).subtype

theorem rootProbe_value (k p q : ℕ) (hp : 0<p) :
    rootProbe k p (stateVec k p q)=(physicalParameter q)^2 := by
  have h:=hatState_curve_probe k p q 0 hp (by omega)
  dsimp only at h
  simpa [rootProbe,stateVec] using h

noncomputable def coeffDual (k p : ℕ) (d : (Fin (k+3)×Bool)→₀ℕ) : W k p→ₗ[ℂ]ℂ where
  toFun f:=MvPolynomial.coeff d f.val
  map_add' _ _:=MvPolynomial.coeff_add _ _ _
  map_smul' _ _:=by simp [MvPolynomial.coeff_smul]

/-- Exact common physical north-pole six-coefficient kernel on W.
All testing functionals are actual (Eq30). The proof uses ordinary
coefficient separation on the finite physical electronic space;
no abstract double-annihilator identification is assumed. -/
theorem common_zero_line (k p : ℕ) (hp : 0<p) (x : W k p) :
    (∀ m : Block (k+3) false→ℕ,targetMeasure k p m x=0) ↔
    ∃ c : ℂ,x=c • stateVec k p (p-1) := by
  constructor
  · intro hx
    let v:=stateVec k p (p-1)
    let R:=rootProbe k p
    have hRv : R v≠0 := by
      change rootProbe k p (stateVec k p (p-1))≠0
      rw [rootProbe_value k p (p-1) hp]
      exact pow_ne_zero _ (target_parameter_nonzero p).1
    let c:=R x/R v
    refine ⟨c,?_⟩
    have hall (L : W k p→ₗ[ℂ]ℂ) : L x=c*L v := by
      let K:=L-(L v/R v)•R
      have hK : K v=0:=by
        unfold K
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        field_simp [hRv]
        <;> ring
      have h := all_target_annihilators k p hp x hx K hK
      unfold K at h
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
      unfold c
      calc
        L x=(L v/R v)*R x:=sub_eq_zero.mp h
        _=R x/R v*L v:=by ring
    apply Subtype.ext
    ext d
    have h:=hall (coeffDual k p d)
    simpa [coeffDual,MvPolynomial.coeff_smul,smul_eq_mul] using h
  · rintro ⟨c,rfl⟩ m
    rw [map_smul,original_target_measure_zero k p hp m,smul_zero]

end FQHEResearch.JainA01CommonZeroLine
