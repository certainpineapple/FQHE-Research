import FQHEResearch.JainSixNestedPolynomial
import FQHEResearch.JainSixLeadingProduct
import FQHEResearch.JainPhysicalTensorProjection

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainPhysicalTensorProjection
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient

/-- Finite exterior coefficient array represented literally as
a polynomial; coefficient extraction is exact also outside the box. -/
noncomputable def boxPoly {I : Type*} [Fintype I] [DecidableEq I] (B : ℕ)
    (F : (I→Fin (B+1))→ℝ) : MvPolynomial I ℝ :=
  ∑ m : I→Fin (B+1),monomial (Finsupp.equivFunOnFinite.symm (fun i=>(m i).val)) (F m)

theorem boxPoly_coeff {I : Type*} [Fintype I] [DecidableEq I] (B : ℕ)
    (F : (I→Fin (B+1))→ℝ) (e : I→₀ℕ) :
    MvPolynomial.coeff e (boxPoly B F)=
      if h : ∀ i,e i≤B then F (fun i=>⟨e i,by have hi:=h i; omega⟩) else 0 := by
  classical
  unfold boxPoly
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases h : ∀ i,e i≤B
  · let m : I→Fin (B+1) := fun i=>⟨e i,by have hi:=h i; omega⟩
    have he : Finsupp.equivFunOnFinite.symm (fun i=>(m i).val)=e := by ext i; rfl
    rw [dif_pos h,Finset.sum_eq_single m]
    · simp [he,m]
    · intro m' _ hm'
      have hne : Finsupp.equivFunOnFinite.symm (fun i=>(m' i).val)≠e := by
        intro hz
        apply hm'
        have hh := Finsupp.equivFunOnFinite.symm.injective (hz.trans he.symm)
        funext i
        apply Fin.ext
        exact congrFun hh i
      simp [hne,Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_univ m)).elim
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro m _
    have hne : Finsupp.equivFunOnFinite.symm (fun i=>(m i).val)≠e := by
      intro he
      apply h
      intro i
      have hh := congrArg (fun d : I→₀ℕ=>d i) he
      change (m i).val=e i at hh
      have hi := (m i).isLt
      omega
    simp [hne,Ne.symm hne]

theorem six_prefix_total {n : ℕ} (hn : 3≤n) (mi : Fin 6→ℕ) (mo : Block n false→ℕ) :
    (∑ c : Fin 3×Bool,combineOutput hn mi mo (prefixEmbed hn c))=∑ i,mi i := by
  rw [← (particleEquiv 3).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change combineOutput hn mi mo (insideFrame hn i).val=mi i
  exact congrFun (combine_inside hn mi mo) i

theorem fullExp_six_degree {n : ℕ} (hn : 3≤n) (d : Fin 6→₀ℕ) (e : Block n false→₀ℕ) :
    orderedDegree 6 (fullExp hn d e)=totalDegree6 d := by
  unfold orderedDegree totalDegree6
  rw [← (splitIndex hn).symm.sum_comp,Fintype.sum_sum_type]
  simp only [splitIndex_symm_inl,splitIndex_symm_inr]
  have hi (i : Fin 6) :
      (if exponentLabel (insideFrame hn i).val<6 then fullExp hn d e (insideFrame hn i).val else 0)=d i := by
    rw [insideFrame_label,if_pos i.isLt]
    change combineOutput hn (fun c=>d c) (fun c=>e c) (insideFrame hn i).val=d i
    exact congrFun (combine_inside hn (fun c=>d c) (fun c=>e c)) i
  have ho (i : Block n false) :
      (if exponentLabel i.val<6 then fullExp hn d e i.val else 0)=0 := by
    have hn' : ¬ exponentLabel i.val<6 := by
      rw [exponent_six_iff]
      simpa [sixCols] using i.prop
    rw [if_neg hn']
  simp_rw [hi,ho]
  simp

/-- Actual first-six leading component of physical native Ψ_q
equals the two common homogeneous internal polynomial directions
with actual exterior polynomial amplitudes. Here the amplitudes
are assembled only over the true physical bounded spectator
exponents; outside that box every actual coefficient is zero. -/
theorem nested_native_rank (n q : ℕ) (hn : 4≤n) (hq : 1≤q) :
    ∃ A B : ExtPoly n,
      splitPoly (by omega : 3≤n)
        (component (orderedDegree 6) (sixDegree q) (shiftedProjectedPolynomial n q (physicalM n q)))=
      MvPolynomial.C A*MvPolynomial.map MvPolynomial.C (directionPoly q 1 0)+
        MvPolynomial.C B*MvPolynomial.map MvPolynomial.C (directionPoly q 0 1) := by
  classical
  let h3 : 3≤n := by omega
  let M := physicalM n q
  let K := physicalFlux n q+1
  have hK : K=q*(2*n-1)+n-1 := by unfold K physicalFlux; omega
  have hex (mo : Block n false→Fin (K+1)) :
      ∃ z : ℝ×ℝ,∀ mi : Fin 6→ℕ,(∑ i,mi i)=sixDegree q →
        MvPolynomial.coeff (exponentVector (combineOutput h3 mi (fun j=>(mo j).val)))
          (shiftedProjectedPolynomial n q M)=
          z.1*commonLocalSum q mi 1 0+z.2*commonLocalSum q mi 0 1 := by
    obtain ⟨a,b,hab⟩ := native_six_common_span n q hn hq M (fun j=>(mo j).val)
    refine ⟨(a,b),?_⟩
    intro mi hm
    apply hab mi
    rw [six_prefix_total h3 mi (fun j=>(mo j).val)]
    exact hm
  let Z := fun mo=>Classical.choose (hex mo)
  have hZ (mo) := Classical.choose_spec (hex mo)
  let A := boxPoly K (fun mo=>(Z mo).1)
  let B := boxPoly K (fun mo=>(Z mo).2)
  refine ⟨A,B,?_⟩
  apply MvPolynomial.ext; intro d
  apply MvPolynomial.ext; intro e
  rw [splitPoly_coeff,coeff_component,fullExp_six_degree]
  simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,directionPoly_coeff]
  by_cases hd : totalDegree6 d=sixDegree q
  · simp only [hd,if_pos rfl,if_true]
    rw [mul_comm A (MvPolynomial.C (commonLocalSum q (fun i=>d i) 1 0)),
      mul_comm B (MvPolynomial.C (commonLocalSum q (fun i=>d i) 0 1))]
    simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul]
    unfold A B
    rw [boxPoly_coeff,boxPoly_coeff]
    by_cases he : ∀ i,e i≤K
    · rw [dif_pos he,dif_pos he]
      let mo : Block n false→Fin (K+1) := fun i=>⟨e i,by have hi:=he i; omega⟩
      change MvPolynomial.coeff (exponentVector (combineOutput h3 (fun i=>d i) (fun j=>(mo j).val)))
        (shiftedProjectedPolynomial n q M)=
        commonLocalSum q (fun i=>d i) 1 0*(Z mo).1+
          commonLocalSum q (fun i=>d i) 0 1*(Z mo).2
      simpa [mul_comm] using hZ mo (fun i=>d i) hd
    · rw [dif_neg he,dif_neg he]
      simp only [mul_zero,add_zero]
      obtain ⟨i,hi⟩ := not_forall.mp he
      by_contra hz
      have hv := actual_coordinate_max n q (by omega) i.val _ hz
      change fullExp h3 d e i.val≤q*(2*n-1)+n-1 at hv
      change combineOutput h3 (fun j=>d j) (fun j=>e j) i.val≤q*(2*n-1)+n-1 at hv
      have hv' : e i≤K := by
        simpa [combineOutput,i.prop,← hK] using hv
      exact hi hv'
  · simp [hd]

end FQHEResearch.JainSixNestedNativeRank
