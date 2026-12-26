import FQHEResearch.JainA01LocalRieszDirection
import FQHEResearch.JainA01CommonZeroLine
import FQHEResearch.JainSixNestedPolynomial

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainActualPartial
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainCuspNormal

def initialSplit (k : ℕ) : Fin (N k+1)≃Fin 6⊕Block (k+3) false :=
  (particleEquiv (k+3)).symm.trans (splitIndex (by omega))

theorem coeff_rename_exact {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I≃J) (f : MvPolynomial I ℂ) (d : I→₀ℕ) :
    MvPolynomial.coeff (Finsupp.mapDomain e d) (MvPolynomial.rename e f)=MvPolynomial.coeff d f := by
  classical
  have hinj : Function.Injective (Finsupp.mapDomain e : (I→₀ℕ)→(J→₀ℕ)) := by
    intro a b h
    ext i
    have he:=congrArg (fun z:J→₀ℕ=>z (e i)) h
    change Finsupp.mapDomain e a (e i)=Finsupp.mapDomain e b (e i) at he
    simpa only [Finsupp.mapDomain_apply e.injective] using he
  conv_lhs=>rw [MvPolynomial.as_sum f]
  simp only [map_sum,MvPolynomial.rename_monomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single d]
  · simp
  · intro a _ hne
    have he : Finsupp.mapDomain e a≠Finsupp.mapDomain e d:=fun h=>hne (hinj h)
    simp [he,Ne.symm he]
  · intro hnot
    have hz : MvPolynomial.coeff d f=0:=not_ne_iff.mp (fun h=>hnot (MvPolynomial.mem_support_iff.mpr h))
    simp [hz]

noncomputable def fullLabel (k p : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) :
    (Fin (k+3)×Bool)→₀ℕ :=
  exponentVector (combineOutput (by omega : 3≤k+3) (fun i=>label16 p a b i) m)

theorem fullLabel_inside (k p : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) (i : Fin 6) :
    fullLabel k p m a b (insideFrame (by omega : 3≤k+3) i).val=label16 p a b i := by
  exact congrFun (combine_inside (by omega : 3≤k+3) (fun i=>label16 p a b i) m) i

theorem fullLabel_outside (k p : ℕ) (m : Block (k+3) false→ℕ) (a b : Bool) (i : Block (k+3) false) :
    fullLabel k p m a b i.val=m i := by
  change combineOutput _ _ m i.val=_
  simp [combineOutput,i.prop]

theorem coeffW_fullLabel (k p : ℕ) (w : W k p) (m : Block (k+3) false→ℕ) (a b : Bool) :
    coeffW k p m a b w=MvPolynomial.coeff (fullLabel k p m a b) w.val:=rfl

theorem coeffW_transport (k p : ℕ) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val)
    (m : Block (k+3) false→ℕ) (a b : Bool) :
    coeffW k p m a b w=MvPolynomial.coeff
      (Finsupp.mapDomain (particleEquiv (k+3)) (fullLabel k p m a b)) f.val := by
  rw [coeffW_fullLabel,hf,particleComplexEquiv,MvPolynomial.renameEquiv_apply]
  exact (coeff_rename_exact (particleEquiv (k+3)) w.val (fullLabel k p m a b)).symm

theorem configExp_merge_initial (k p : ℕ) (u : Config 5 (flux k p))
    (v : Block (k+3) false→Fin (flux k p+1)) (a b : Bool)
    (hu : ∀ i,(u i).val=label16 p a b i) :
    configExponent (mergeCfg (initialSplit k) u v)=
      Finsupp.mapDomain (particleEquiv (k+3)) (fullLabel k p (fun i=>(v i).val) a b) := by
  ext j
  obtain ⟨i,rfl⟩:=(particleEquiv (k+3)).surjective j
  refine Eq.trans ?_ (Finsupp.mapDomain_apply (particleEquiv (k+3)).injective
    (fullLabel k p (fun j=>(v j).val) a b) i).symm
  change (mergeCfg (initialSplit k) u v ((particleEquiv (k+3)) i)).val=_
  have he : initialSplit k ((particleEquiv (k+3)) i)=splitIndex (by omega : 3≤k+3) i := by
    change splitIndex (by omega : 3≤k+3) ((particleEquiv (k+3)).symm ((particleEquiv (k+3)) i))=
      splitIndex (by omega : 3≤k+3) i
    exact congrArg (splitIndex (by omega : 3≤k+3)) ((particleEquiv (k+3)).symm_apply_apply i)
  unfold mergeCfg
  rw [he]
  by_cases h:sixCols i=true
  · have hs : splitIndex (by omega : 3≤k+3) i=
      Sum.inl ((insideFrame (by omega : 3≤k+3)).symm ⟨i,h⟩) := by
      simp [splitIndex,partition,h]
    rw [hs]
    change (u ((insideFrame (by omega : 3≤k+3)).symm ⟨i,h⟩)).val=_
    rw [hu]
    have hframe : ((insideFrame (by omega : 3≤k+3))
        ((insideFrame (by omega : 3≤k+3)).symm ⟨i,h⟩)).val=i:=
      congrArg Subtype.val ((insideFrame (by omega : 3≤k+3)).apply_symm_apply ⟨i,h⟩)
    exact (fullLabel_inside k p (fun j=>(v j).val) a b
      ((insideFrame (by omega : 3≤k+3)).symm ⟨i,h⟩)).symm.trans
      (congrArg (fun j=>fullLabel k p (fun l=>(v l).val) a b j) hframe)
  · have hf : sixCols i=false:=by cases h':sixCols i <;> simp_all
    have hs : splitIndex (by omega : 3≤k+3) i=Sum.inr ⟨i,hf⟩ := by
      simp [splitIndex,partition,h]
    rw [hs]
    exact (fullLabel_outside k p (fun i=>(v i).val) a b ⟨i,hf⟩).symm

theorem coeffW_outside_cap (k p : ℕ) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val) (m : Block (k+3) false→ℕ)
    (a b : Bool) (i : Block (k+3) false) (hi : flux k p<m i) :
    coeffW k p m a b w=0 := by
  rw [coeffW_transport k p w f hf]
  by_contra hn
  have hc:=MvPolynomial.monomial_le_degreeOf ((particleEquiv (k+3)) i.val)
    (MvPolynomial.mem_support_iff.mpr hn)
  rw [Finsupp.mapDomain_apply (particleEquiv (k+3)).injective,fullLabel_outside] at hc
  exact (not_le_of_gt hi) (hc.trans (f.prop _))

theorem coeffW_inside_cap (k p : ℕ) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val) (m : Block (k+3) false→ℕ)
    (a b : Bool) (i : Fin 6) (hi : flux k p<label16 p a b i) :
    coeffW k p m a b w=0 := by
  rw [coeffW_transport k p w f hf]
  have hneq : ¬MvPolynomial.coeff (Finsupp.mapDomain (particleEquiv (k+3))
      (fullLabel k p m a b)) f.val≠0 := by
    intro hn
    have hc:=MvPolynomial.monomial_le_degreeOf ((particleEquiv (k+3))
      (insideFrame (by omega : 3≤k+3) i).val) (MvPolynomial.mem_support_iff.mpr hn)
    rw [Finsupp.mapDomain_apply (particleEquiv (k+3)).injective,fullLabel_inside] at hc
    exact (not_le_of_gt hi) (hc.trans (f.prop _))
  exact not_ne_iff.mp hneq

/-- The physical leading six ordinary coefficient of each actual
spectator state is literally the coefficient of the six-particle
slice in its own fixed-flux polynomial (including out-of-cap
zeros). This binds the earlier electronic Eq16 tuple to actual H. -/
theorem coeffW_eq_slice (k p : ℕ) (w : W k p) (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val)
    (v : Block (k+3) false→Fin (flux k p+1)) (a b : Bool) :
    coeffW k p (fun i=>(v i).val) a b w=
      MvPolynomial.coeff (label16 p a b) (spectatorExtract (initialSplit k) v f).val := by
  by_cases h : ∀ i,label16 p a b i≤flux k p
  · let u : Config 5 (flux k p):=fun i=>⟨label16 p a b i,by have hi:=h i; omega⟩
    have hu : configExponent u=label16 p a b := by ext i; rfl
    rw [← hu]
    change _=coeffVector (spectatorExtract (initialSplit k) v f) u
    rw [spectatorExtract_coeff]
    change _=MvPolynomial.coeff (configExponent (mergeCfg (initialSplit k) u v)) f.val
    rw [configExp_merge_initial k p u v a b (fun _=>rfl)]
    exact coeffW_transport k p w f hf _ a b
  · obtain ⟨i,hi⟩:=not_forall.mp h
    have hgt : flux k p<label16 p a b i:=by omega
    rw [coeffW_inside_cap k p w f hf _ a b i hgt]
    by_contra hn
    have hh:=MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr (Ne.symm hn))
    exact hi (hh.trans ((spectatorExtract (initialSplit k) v f).prop i))

end FQHEResearch.JainA01OriginalLocalBinding
