import FQHEResearch.JainSixNativeRank
import FQHEResearch.JainSixDirectionPolynomials
import FQHEResearch.JainRowMonomialAction
import Mathlib.Algebra.MvPolynomial.Equiv

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainRowMonomialAction

abbrev ExtPoly (n : ℕ) := MvPolynomial (Block n false) ℝ
abbrev Nested (n : ℕ) := MvPolynomial (Fin 6) (ExtPoly n)

def splitIndex {n : ℕ} (hn : 3≤n) : Part n ≃ Fin 6 ⊕ Block n false :=
  (partition n).trans (Equiv.sumCongr (insideFrame hn).symm (Equiv.refl _))

theorem splitIndex_symm_inl {n : ℕ} (hn : 3≤n) (i : Fin 6) :
    (splitIndex hn).symm (Sum.inl i)=(insideFrame hn i).val := by
  simp [splitIndex,FQHEResearch.JainSixVandermondeSplit.partition]

theorem splitIndex_symm_inr {n : ℕ} (hn : 3≤n) (i : Block n false) :
    (splitIndex hn).symm (Sum.inr i)=i.val := by
  simp [splitIndex,FQHEResearch.JainSixVandermondeSplit.partition]

/-- Actual split-variable polynomial algebra equivalence.
Use the pinned Mathlib sumAlgEquiv (outer variables become
coefficient polynomials, inner Fin6 remain polynomial variables). -/
noncomputable def splitPoly {n : ℕ} (hn : 3≤n) :
    MvPolynomial (Part n) ℝ ≃ₐ[ℝ] Nested n :=
  (MvPolynomial.renameEquiv ℝ (splitIndex hn)).trans
    (MvPolynomial.sumAlgEquiv ℝ (Fin 6) (Block n false))

theorem splitPoly_C {n : ℕ} (hn : 3≤n) (r : ℝ) :
    splitPoly hn (MvPolynomial.C r)=MvPolynomial.C (MvPolynomial.C r) := by
  exact (splitPoly hn).commutes r

theorem splitPoly_X_inner {n : ℕ} (hn : 3≤n) (i : Fin 6) :
    splitPoly hn (MvPolynomial.X (insideFrame hn i).val)=MvPolynomial.X i := by
  have he : splitIndex hn (insideFrame hn i).val=Sum.inl i := by
    rw [← splitIndex_symm_inl hn i,Equiv.apply_symm_apply]
  simp [splitPoly,MvPolynomial.renameEquiv_apply,he,MvPolynomial.sumAlgEquiv_apply]

theorem splitPoly_X_outer {n : ℕ} (hn : 3≤n) (i : Block n false) :
    splitPoly hn (MvPolynomial.X i.val)=MvPolynomial.C (MvPolynomial.X i) := by
  have he : splitIndex hn i.val=Sum.inr i := by
    rw [← splitIndex_symm_inr hn i,Equiv.apply_symm_apply]
  simp [splitPoly,MvPolynomial.renameEquiv_apply,he,MvPolynomial.sumAlgEquiv_apply]

noncomputable def innerExp {n : ℕ} (hn : 3≤n) (d : Part n→₀ℕ) : Fin 6→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>(d (insideFrame hn i).val))

noncomputable def outerExp {n : ℕ} (d : Part n→₀ℕ) : Block n false→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>d i.val)

noncomputable def fullExp {n : ℕ} (hn : 3≤n) (d : Fin 6→₀ℕ) (e : Block n false→₀ℕ) :
    Part n→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (combineOutput hn (fun i=>d i) (fun j=>e j))

theorem inner_fullExp {n : ℕ} (hn : 3≤n) (d : Fin 6→₀ℕ) (e : Block n false→₀ℕ) :
    innerExp hn (fullExp hn d e)=d := by
  ext i
  change combineOutput hn (fun c=>d c) (fun j=>e j) (insideFrame hn i).val=d i
  exact congrFun (combine_inside hn (fun c=>d c) (fun j=>e j)) i

theorem outer_fullExp {n : ℕ} (hn : 3≤n) (d : Fin 6→₀ℕ) (e : Block n false→₀ℕ) :
    outerExp (fullExp hn d e)=e := by
  ext i
  change combineOutput hn (fun c=>d c) (fun j=>e j) i.val=e i
  simp [combineOutput,i.prop]

theorem full_splitExp {n : ℕ} (hn : 3≤n) (d : Part n→₀ℕ) :
    fullExp hn (innerExp hn d) (outerExp d)=d := by
  ext i
  change combineOutput hn (fun j=>d (insideFrame hn j).val) (fun j=>d j.val) i=d i
  unfold combineOutput
  split
  · rename_i h
    change d ((insideFrame hn) ((insideFrame hn).symm ⟨i,h⟩)).val=d i
    rw [Equiv.apply_symm_apply]
  · rfl

/-- Exact monomial splitting into nested coefficient and
inner exponent, by literal finite coordinate products. -/
theorem splitPoly_monomial {n : ℕ} (hn : 3≤n) (d : Part n→₀ℕ) (r : ℝ) :
    splitPoly hn (monomial d r)=monomial (innerExp hn d) (monomial (outerExp d) r) := by
  classical
  have he : Finsupp.equivFunOnFinite.symm (fun i=>d i)=d := by ext i; rfl
  have heP : monomial d r = productTerm (fun i=>d i) r := by rw [productTerm_monomial,he]
  rw [heP]
  unfold productTerm
  simp only [map_mul,map_prod,map_pow,splitPoly_C]
  rw [← (splitIndex hn).symm.prod_comp,Fintype.prod_sum_type]
  simp only [splitIndex_symm_inl,splitIndex_symm_inr,splitPoly_X_inner,splitPoly_X_outer]
  have hOuter := congrArg (MvPolynomial.C : ExtPoly n→+*Nested n)
    (productTerm_monomial (fun i : Block n false=>d i.val) r)
  unfold productTerm at hOuter
  simp only [map_mul,map_prod,map_pow] at hOuter
  change MvPolynomial.C (MvPolynomial.C r)*
    ((∏ i : Fin 6,(MvPolynomial.X i : Nested n)^(d (insideFrame hn i).val))*
    (∏ i : Block n false,(MvPolynomial.C (MvPolynomial.X i) : Nested n)^(d i.val)))=_
  change _=monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin 6=>d (insideFrame hn i).val))
      (monomial (Finsupp.equivFunOnFinite.symm (fun i : Block n false=>d i.val)) r)
  rw [← productTerm_monomial]
  unfold productTerm
  rw [← hOuter]
  ring

/-- Exact actual real monomial coefficient equals the nested
outer coefficient of its inner coefficient polynomial. -/
theorem splitPoly_coeff {n : ℕ} (hn : 3≤n) (P : MvPolynomial (Part n) ℝ)
    (d : Fin 6→₀ℕ) (e : Block n false→₀ℕ) :
    MvPolynomial.coeff e (MvPolynomial.coeff d (splitPoly hn P))=
      MvPolynomial.coeff (fullExp hn d e) P := by
  classical
  have hsum : P=∑ a∈P.support,monomial a (MvPolynomial.coeff a P) := by
    ext a
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      simp [hne,Ne.symm hne]
    · intro hnot
      have hz : MvPolynomial.coeff a P=0 :=
        not_ne_iff.mp (fun h=>hnot (MvPolynomial.mem_support_iff.mpr h))
      simp [hz]
  nth_rewrite 1 [hsum]
  simp only [map_sum,splitPoly_monomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (fullExp hn d e)]
  · simp [inner_fullExp,outer_fullExp]
  · intro a _ ha
    by_cases hi : innerExp hn a=d
    · have he : outerExp a≠e := by
        intro he
        apply ha
        rw [← hi,← he,full_splitExp]
      simp [hi,he,Ne.symm he]
    · simp [hi,Ne.symm hi]
  · intro hnot
    have hz : MvPolynomial.coeff (fullExp hn d e) P=0 :=
      not_ne_iff.mp (fun h=>hnot (MvPolynomial.mem_support_iff.mpr h))
    simp [hz]

end FQHEResearch.JainSixNestedPolynomial
