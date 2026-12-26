import FQHEResearch.JainSixNestedNativeRank
import FQHEResearch.JainSixLeadingDelta
import FQHEResearch.FiniteMvPolynomialDomain

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixLeadingProduct
open FQHEResearch.JainSixLeadingDelta
open FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainPrefixLeading

abbrev InsideEdge := {e : Fin 6×Fin 6 // e.1.val<e.2.val}

noncomputable def delta6 : MvPolynomial (Fin 6) ℝ :=
  ∏ e : InsideEdge,(MvPolynomial.X e.val.2-MvPolynomial.X e.val.1)

/-- Actual inner-inner edges are exactly the ordered edges of
the common six variables, no missing or double counted pair. -/
def innerEdgeEquiv {n : ℕ} (hn : 3≤n) :
    InsideEdge ≃ {e : FullEdge n // exponentLabel e.val.2<6} where
  toFun e := ⟨⟨((insideFrame hn e.val.1).val,(insideFrame hn e.val.2).val),by
      simpa only [insideFrame_label] using e.prop⟩,by
      rw [insideFrame_label]; exact e.val.2.isLt⟩
  invFun e :=
    let a : Block n true := ⟨e.val.val.1,by
      have h : exponentLabel e.val.val.1<6 := lt_trans e.val.prop e.prop
      simp [sixCols,← exponent_six_iff,h]⟩
    let b : Block n true := ⟨e.val.val.2,by simp [sixCols,← exponent_six_iff,e.prop]⟩
    ⟨((insideFrame hn).symm a,(insideFrame hn).symm b),by
      have ha := insideFrame_label hn ((insideFrame hn).symm a)
      have hb := insideFrame_label hn ((insideFrame hn).symm b)
      rw [Equiv.apply_symm_apply] at ha hb
      rw [← ha,← hb]
      exact e.val.prop⟩
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext <;> simp
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> simp

/-- Literal exterior polynomial: every crossing difference has
only its later variable, all exterior-exterior edges remain
differences. The constructor proofs ensure no inner variable
can occur in this polynomial. -/
noncomputable def externalLeading (n : ℕ) : ExtPoly n :=
  ∏ e : FullEdge n,
    if hb : exponentLabel e.val.2<6 then 1
    else
      let b : Block n false := ⟨e.val.2,by simpa [sixCols,← exponent_six_iff] using hb⟩
      if ha : exponentLabel e.val.1<6 then MvPolynomial.X b
      else
        let a : Block n false := ⟨e.val.1,by simpa [sixCols,← exponent_six_iff] using ha⟩
        MvPolynomial.X b-MvPolynomial.X a

theorem extPoly_noZeroDivisors (n : ℕ) : NoZeroDivisors (ExtPoly n) := by
  classical
  let E := MvPolynomial.renameEquiv ℝ (Fintype.equivFin (Block n false))
  letI : NoZeroDivisors (MvPolynomial (Fin (Fintype.card (Block n false))) ℝ) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors ℝ _
  constructor
  intro P Q h
  have hh := congrArg E h
  simp only [map_mul,map_zero] at hh
  rcases mul_eq_zero.mp hh with hp|hq
  · left
    apply E.injective
    simpa using hp
  · right
    apply E.injective
    simpa using hq

theorem externalLeading_ne (n : ℕ) : externalLeading n≠0 := by
  classical
  letI : NoZeroDivisors (ExtPoly n) := extPoly_noZeroDivisors n
  unfold externalLeading
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  split_ifs with hb ha
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _
  · apply sub_ne_zero.mpr
    apply MvPolynomial.X_injective.ne
    intro he
    have hv := congrArg Subtype.val he
    change e.val.2=e.val.1 at hv
    have hlt:=e.prop
    rw [hv] at hlt
    omega

theorem delta6_ne : delta6≠0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin 6) ℝ) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors ℝ 6
  unfold delta6
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  apply sub_ne_zero.mpr
  apply MvPolynomial.X_injective.ne
  intro he
  have hlt:=e.prop
  rw [he] at hlt
  omega

theorem splitPoly_innerDelta {n : ℕ} (hn : 3≤n) :
    splitPoly hn (innerDelta n)=MvPolynomial.map MvPolynomial.C delta6 := by
  classical
  unfold innerDelta delta6
  rw [← Finset.prod_filter]
  rw [Finset.prod_subtype (p:=fun e : FullEdge n=>exponentLabel e.val.2<6)
    (Finset.univ.filter _) (by intro i; simp) fullEdgeFactor]
  rw [← (innerEdgeEquiv hn).prod_comp]
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro e _
  change splitPoly hn (MvPolynomial.X (insideFrame hn e.val.2).val-
    MvPolynomial.X (insideFrame hn e.val.1).val)=_
  rw [map_sub,splitPoly_X_inner,splitPoly_X_inner,map_sub,MvPolynomial.map_X,MvPolynomial.map_X]

theorem splitPoly_outerDelta {n : ℕ} (hn : 3≤n) :
    splitPoly hn (outerDeltaLead n)=MvPolynomial.C (externalLeading n) := by
  classical
  unfold outerDeltaLead externalLeading
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hb : exponentLabel e.val.2<6
  · simp [hb]
  · by_cases ha : exponentLabel e.val.1<6
    · let b : Block n false := ⟨e.val.2,by simpa [sixCols,← exponent_six_iff] using hb⟩
      have hX : splitPoly hn (MvPolynomial.X e.val.2)=MvPolynomial.C (MvPolynomial.X b) :=
        splitPoly_X_outer hn b
      simpa [hb,ha,edgeLead,b] using hX
    · let b : Block n false := ⟨e.val.2,by simpa [sixCols,← exponent_six_iff] using hb⟩
      let a : Block n false := ⟨e.val.1,by simpa [sixCols,← exponent_six_iff] using ha⟩
      simp only [hb,ha,if_false,false_and,dif_neg,edgeLead,fullEdgeFactor,map_sub]
      rw [show splitPoly hn (MvPolynomial.X e.val.2)=MvPolynomial.C (MvPolynomial.X b) from splitPoly_X_outer hn b,
        show splitPoly hn (MvPolynomial.X e.val.1)=MvPolynomial.C (MvPolynomial.X a) from splitPoly_X_outer hn a]
      simp only [dif_neg (show ¬ False by decide)]
      change C (X b)-C (X a)=C (X b-X a)
      rw [map_sub]

theorem splitPoly_leadingDelta {n : ℕ} (hn : 3≤n) :
    splitPoly hn (component (orderedDegree 6) 15 (orderedVandermonde n))=
      MvPolynomial.map MvPolynomial.C delta6*MvPolynomial.C (externalLeading n) := by
  rw [leadingDelta_inner_outer n hn,map_mul,splitPoly_innerDelta hn,splitPoly_outerDelta hn]

/-- Actual arbitrary-p leading nested physical quotient has
EXACTLY the common inner Δ6 power and nonzero exterior leading
factor, with the same residual component Q as native q. -/
theorem nested_target_leading (n p q : ℕ) (hn : 3≤n) (hp : 0<p) (hq : 0<q)
    (Q : Poly n) (hQ : Q≠0)
    (hdiv : shiftedProjectedPolynomial n q (physicalM n q)=
      (orderedVandermonde n)^(q-1)*Q) :
    splitPoly hn (component (orderedDegree 6) (15*p+9) ((orderedVandermonde n)^(p-1)*Q))=
      MvPolynomial.C ((externalLeading n)^(p-1))*
        (MvPolynomial.map MvPolynomial.C (delta6^(p-1))*splitPoly hn (component (orderedDegree 6) 24 Q)) := by
  rw [six_target_component_quotient n p q hn hp hq Q hQ hdiv,map_mul,map_pow,
    splitPoly_leadingDelta hn,mul_pow,map_pow,map_pow]
  ring

end FQHEResearch.JainSixNestedDelta
