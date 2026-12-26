import FQHEResearch.JainA02OriginalEq13

open Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA04Original
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02CurveRealization
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCurveSectionBasis
open FQHEResearch.JainPhysicalCurveProbes
open FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainCuspNormal

noncomputable def sectionSpace (n d : ℕ) : Submodule ℂ ℂ[X] where
  carrier := {f|V n d f}
  zero_mem' := by simp [V]
  add_mem' := by
    intro f g hf hg
    refine ⟨le_trans (natDegree_add_le f g) (max_le hf.1 hg.1),?_⟩
    rw [coeff_add,coeff_add]
    linear_combination hf.2+hg.2
  smul_mem' := by
    intro r f hf
    change V n d (r • f)
    rw [Algebra.smul_def]
    change V n d (C r*f)
    refine ⟨le_trans (natDegree_C_mul_le _ _) hf.1,?_⟩
    rw [coeff_C_mul,coeff_C_mul]
    linear_combination r*hf.2

noncomputable def stateVec (k p q : ℕ) : W k p :=
  ⟨hatState k p q,Submodule.subset_span (Set.mem_range_self q)⟩

theorem section_unique_values (f g : ℂ[X])
    (h : ∀ q,f.eval (physicalParameter q)=g.eval (physicalParameter q)) : f=g := by
  have hz : f-g=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective physicalParameter_injective).mono
    intro x hx
    obtain ⟨q,rfl⟩:=hx
    change (f-g).eval (physicalParameter q)=0
    rw [eval_sub,h,sub_self]
  exact sub_eq_zero.mp hz

noncomputable def measuredSection (k p : ℕ) (hp : 0<p) (L : W k p→ₗ[ℂ]ℂ) :
    sectionSpace (k+3) ((k+4)/2) :=
  let h:=(original_W_eq_Z k p hp).2.2 L
  ⟨Classical.choose h.exists,(Classical.choose_spec h.exists).1⟩

theorem measuredSection_eval (k p : ℕ) (hp : 0<p) (L : W k p→ₗ[ℂ]ℂ) (q : ℕ) :
    (measuredSection k p hp L).val.eval (physicalParameter q)=L (stateVec k p q) :=
  ((Classical.choose_spec ((original_W_eq_Z k p hp).2.2 L).exists).2 q).symm

noncomputable def measuredLinear (k p : ℕ) (hp : 0<p) :
    (W k p→ₗ[ℂ]ℂ)→ₗ[ℂ]sectionSpace (k+3) ((k+4)/2) where
  toFun := measuredSection k p hp
  map_add' L K:=by
    apply Subtype.ext
    apply section_unique_values
    intro q
    change (measuredSection k p hp (L+K)).val.eval _=
      ((measuredSection k p hp L).val+(measuredSection k p hp K).val).eval _
    rw [eval_add,measuredSection_eval,measuredSection_eval,measuredSection_eval]
    exact LinearMap.add_apply _ _ _
  map_smul' r L:=by
    apply Subtype.ext
    apply section_unique_values
    intro q
    change (measuredSection k p hp (r•L)).val.eval (physicalParameter q)=
      (r • (measuredSection k p hp L).val).eval (physicalParameter q)
    rw [Algebra.smul_def]
    change (measuredSection k p hp (r•L)).val.eval _=
      (C r*(measuredSection k p hp L).val).eval _
    rw [eval_mul,eval_C,measuredSection_eval,measuredSection_eval]
    rfl

theorem measuredLinear_injective (k p : ℕ) (hp : 0<p) :
    Function.Injective (measuredLinear k p hp) := by
  intro L K he
  apply LinearMap.ext
  intro v
  have hz (q : ℕ) : L (stateVec k p q)=K (stateVec k p q):=by
    have h:=congrArg (fun f : sectionSpace (k+3) ((k+4)/2)=>f.val.eval (physicalParameter q)) he
    change (measuredSection k p hp L).val.eval _=(measuredSection k p hp K).val.eval _ at h
    simpa only [measuredSection_eval] using h
  -- The actual normalized family spans W by its definition.
  have hall : ∀ f : CPoly (k+3),∀ hf : f∈W k p,L ⟨f,hf⟩=K ⟨f,hf⟩ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf=>
      obtain ⟨q,rfl⟩:=hf
      exact hz q
    | zero=>exact map_zero _ |>.trans (map_zero _).symm
    | add f g hf hg hF hG=>
      change L (⟨f,hf⟩+⟨g,hg⟩)=K (⟨f,hf⟩+⟨g,hg⟩)
      rw [map_add,map_add,hF,hG]
    | smul r f hf hF=>
      change L (r•⟨f,hf⟩)=K (r•⟨f,hf⟩)
      rw [map_smul,map_smul,hF]
  exact hall v.val v.prop

theorem measuredLinear_surjective (k p : ℕ) (hp : 0<p) :
    Function.Surjective (measuredLinear k p hp) := by
  intro f
  let J:=(JainA02FluxBasis.fluxCoeffEquiv (N k) (flux k p)).toLinearMap.comp (ZtoFlux k p)
  have hJ : Function.Injective J:=(JainA02FluxBasis.fluxCoeffEquiv _ _).injective.comp (ZtoFlux_injective _ _)
  letI : FiniteDimensional ℂ (Z k p):=FiniteDimensional.of_injective J hJ
  letI : FiniteDimensional ℂ (Zpair k p):=FiniteDimensional.of_injective (ZpairEquiv k p).toLinearMap (ZpairEquiv _ _).injective
  let T : W k p→ₗ[ℂ]Zpair k p := (W k p).subtype.codRestrict _ (fun f=>(W_le_Zpair k p hp) f.prop)
  have hT : Function.Injective T:=fun _ _ h=>Subtype.ext (congrArg (fun f : Zpair k p=>f.val) h)
  letI : FiniteDimensional ℂ (W k p):=FiniteDimensional.of_injective T hT
  let d:=(k+4)/2
  obtain ⟨c,a,he⟩:=curve_section_reconstruct (k+3) d (by dsimp [d]; omega) f.val f.prop
  let probe0 := (rdLinear (k+1) p (extendWord (fun _ : Fin (k+1)=>true))).comp (W k p).subtype
  let probeJ (j : Fin (d-1)) : W k p→ₗ[ℂ]ℂ :=
    let w:=probeWord j.val (k-2*j.val)
    let hw : w.length=k+1 := by
      rw [probeWord_length]
      have hj:=j.isLt
      dsimp [d] at hj
      omega
    (rdLinear (k+1) p (extendWord (wordOfList w hw))).comp (W k p).subtype
  let L:=probeCombination probe0 probeJ (c,a)
  refine ⟨L,?_⟩
  apply Subtype.ext
  apply section_unique_values
  intro q
  rw [show (measuredLinear k p hp L).val.eval (physicalParameter q)=L (stateVec k p q) from measuredSection_eval k p hp L q,he]
  apply probe_eval (k+3) (stateVec k p q) _ probe0 probeJ
  · exact hatState_allD k p q hp
  · intro j
    have hj:=j.isLt
    dsimp [d] at hj
    exact hatState_curve_probe k p q j.val hp (by omega)

/-- Literal original Eq4 linear isomorphism W*≃V_n with
correct physical normalization, actual evaluation identity
on every positive integer q. -/
noncomputable def original_Eq4_equiv (k p : ℕ) (hp : 0<p) :
    (W k p→ₗ[ℂ]ℂ)≃ₗ[ℂ]sectionSpace (k+3) ((k+4)/2) :=
  LinearEquiv.ofBijective (measuredLinear k p hp)
    ⟨measuredLinear_injective k p hp,measuredLinear_surjective k p hp⟩

theorem original_Eq4_eval (k p : ℕ) (hp : 0<p) (L : W k p→ₗ[ℂ]ℂ) (q : ℕ) :
    (original_Eq4_equiv k p hp L).val.eval (physicalParameter q)=L (stateVec k p q) :=
  measuredSection_eval k p hp L q

end FQHEResearch.JainA02OriginalEq4
