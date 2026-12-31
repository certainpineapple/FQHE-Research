import FQHEResearch.JainJK02Hyperplane

namespace FQHEResearch.JainJK02CommonLine
open JainJK02Hyperplane JainJK02NormalAt JainJK02Curve
open JainA01CommonZeroLine JainA02ActualCurve JainA02OriginalEq4
open JainCuspHyperplaneSpan JainCuspSections JainSixVandermondeSplit

theorem all_annihilatorsAt (k p : ℕ) (hp : 0<p) (t : ℂ) (ht0 : t≠0) (hn : 12*t-8≠0) (x : W k p)
    (hx : ∀ m : Block (k+3) false→ℕ, rowAt k p t m x=0)
    (L : W k p→ₗ[ℂ]ℂ) (hL : L (curveState k p hp t)=0) : L x=0 := by
  let E:=original_Eq4_equiv k p hp
  let I:=(evDual k p x).comp E.symm.toLinearMap
  let S:=(LinearMap.ker I).map (sectionSpace (k+3) ((k+4)/2)).subtype
  have hle : sectionSpanAt k p hp t≤S := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨m,rfl⟩:=hf
    refine ⟨E (rowAt k p t m),?_,rfl⟩
    change I (E (rowAt k p t m))=0
    change E.symm (E (rowAt k p t m)) x=0
    rw [LinearEquiv.symm_apply_apply]
    exact hx m
  have ht : target (k+3) ((k+4)/2) t (E L).val := by
    refine ⟨(E L).prop,?_⟩
    rw [show (E L).val.eval t=L (curveState k p hp t) from
      (curveState_value k p hp t L).symm,hL]
  have hm : (E L).val∈S := hle (by rw [sectionSpanAt_eq k p hp t ht0 hn]; exact ht)
  obtain ⟨g,hg,he⟩:=hm
  have he' : g=E L:=Subtype.ext he
  change I g=0 at hg
  rw [he'] at hg
  change E.symm (E L) x=0 at hg
  rwa [LinearEquiv.symm_apply_apply] at hg

theorem common_zero_lineAt (k p : ℕ) (hp : 0<p) (t : ℂ) (ht : t≠0) (hn : 12*t-8≠0) (x : W k p) :
    (∀ m : Block (k+3) false→ℕ,rowAt k p t m x=0) ↔
    ∃ c : ℂ,x=c • curveState k p hp t := by
  constructor
  · intro hx
    let v:=curveState k p hp t
    let R:=rootProbe k p
    have hRv : R v≠0 := by
      change rootProbe k p (curveState k p hp t)≠0
      rw [curveState_root k p hp t]
      exact pow_ne_zero _ ht
    let c:=R x/R v
    refine ⟨c,?_⟩
    have hall (L : W k p→ₗ[ℂ]ℂ) : L x=c*L v := by
      let K:=L-(L v/R v)•R
      have hK : K v=0:=by
        unfold K
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        field_simp [hRv]
      have h := all_annihilatorsAt k p hp t ht hn x hx K hK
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
    rw [map_smul,rowAt_curve_zero k p hp t m,smul_zero]

end FQHEResearch.JainJK02CommonLine
