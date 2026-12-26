import FQHEResearch.JainA02CanonicalGrouping
import FQHEResearch.JainA02CollapseDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02ResidualDetector
open FQHEResearch.JainA02CanonicalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq15Terminal
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15MixedFactor
open FQHEResearch.JainA02CollapseDegree

/-- The actual residual constraints derived from Eq14:
separate symmetry, degree bounds and the five-point diagonal.
This structure is not the desired rank statement. -/
structure ResidualContract {k h : ℕ} (T : RPoly k (2*h)) : Prop where
  centerSym : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) T=T
  centerDegree : ∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) T≤2*h
  singletonDegree : ∀ t : Fin (2*h),MvPolynomial.degreeOf (Sum.inr t) T≤k-h-1
  five : ∀ i j : Fin k,i≠j→∀ t : Fin (2*h),MvPolynomial.rename (collapseCenterPair i j t) T=0
  allowed : h+1≤k

/-- Derived true grouped residual bounds via fibers' summed
coordinate degrees. No numerical leading-state data enters. -/
theorem grouped_residual_degree {k h : ℕ} (T : RPoly k (2*h))
    (hT : ResidualContract T) (g : Fin k→Fin k) :
    (∀ i : Fin k,MvPolynomial.degreeOf (Sum.inl i) (restriction g T)≤2*h*size g i) ∧
    (∀ t : Fin (2*h),MvPolynomial.degreeOf (Sum.inr t) (restriction g T)≤k-h-1) := by
  classical
  let B : Fin k⊕Fin (2*h)→ℕ := fun i=>match i with
    | Sum.inl _=>2*h
    | Sum.inr _=>k-h-1
  have hB : ∀ i,MvPolynomial.degreeOf i T≤B i := by
    intro i
    cases i with
    | inl i=>exact hT.centerDegree i
    | inr t=>exact hT.singletonDegree t
  constructor
  · intro i
    have he := collapse_degree_bound (Sum.map g id) T B hB (Sum.inl i)
    change MvPolynomial.degreeOf (Sum.inl i) (restriction g T)≤_
    apply le_trans he
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr_ne_inl,if_false,Finset.sum_const_zero,add_zero,B]
    rw [← Finset.sum_filter]
    change (∑ _j∈fiber g i,2*h)≤_
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold size
    simp [Nat.mul_comm]
  · intro t
    have he := collapse_degree_bound (Sum.map g id) T B hB (Sum.inr t)
    change MvPolynomial.degreeOf (Sum.inr t) (restriction g T)≤_
    apply le_trans he
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl_ne_inr,Sum.inr.injEq,if_false,
      Finset.sum_const_zero,zero_add,B]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h=>False.elim (h (Finset.mem_univ _))

/-- Fixed exponent index of the known canonical Eq15 factor,
not a choice depending on the residual state. -/
noncomputable def detectorExp (k h : ℕ) : (Fin k⊕Fin (2*h))→₀ℕ := by
  classical
  let F := Eq15Factor (s:=2*h) (canonicalGrouping k h)
  exact if hF : ∃ d,MvPolynomial.coeff d F≠0 then Classical.choose hF else 0

theorem detectorExp_nonzero {k h : ℕ}
    (hF : Eq15Factor (s:=2*h) (canonicalGrouping k h)≠0) :
    MvPolynomial.coeff (detectorExp k h) (Eq15Factor (s:=2*h) (canonicalGrouping k h))≠0 := by
  classical
  have he : ∃ d,MvPolynomial.coeff d (Eq15Factor (s:=2*h) (canonicalGrouping k h))≠0 := by
    by_contra hn
    apply hF
    ext d
    push_neg at hn
    rw [hn d,MvPolynomial.coeff_zero]
  unfold detectorExp
  rw [dif_pos he]
  exact Classical.choose_spec he

/-- A single fixed linear detector of every nonzero admissible
residual in the physical k,h layer. At h=0 T is constant.
At h>0 true maximal grouping, Eq15 scalar and canonical orbit
prove nonzero at the fixed detector coefficient. -/
noncomputable def residualDetector (k h : ℕ) : RPoly k (2*h)→ₗ[ℂ]ℂ where
  toFun T := if h=0 then MvPolynomial.coeff 0 T else
    MvPolynomial.coeff (detectorExp k h) (restriction (canonicalGrouping k h) T)
  map_add' := by
    intro T U
    split_ifs <;> simp [restriction,MvPolynomial.coeff_add]
  map_smul' := by
    intro r T
    split_ifs <;> simp [restriction,MvPolynomial.coeff_smul]

theorem zero_degree_const {I : Type*} [Fintype I] [DecidableEq I]
    (T : MvPolynomial I ℂ) (h : ∀ i,MvPolynomial.degreeOf i T=0) :
    T=MvPolynomial.C (MvPolynomial.coeff 0 T) := by
  classical
  ext d
  by_cases hd : d=0
  · subst d; simp
  · have hz : MvPolynomial.coeff d T=0 := by
      by_contra hn
      apply hd
      ext i
      have he:=MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hn)
      rw [h i] at he
      simp
      omega
    simp [hz,hd,Ne.symm hd,MvPolynomial.coeff_C]

theorem residualDetector_nonzero {k h : ℕ} (T : RPoly k (2*h))
    (hT : ResidualContract T) (hne : T≠0) : residualDetector k h T≠0 := by
  classical
  by_cases h0 : h=0
  · subst h
    have hc (i : Fin k⊕Fin (2*0)) : MvPolynomial.degreeOf i T=0 := by
      cases i with
      | inl i=>have he:=hT.centerDegree i; omega
      | inr t=>exact Fin.elim0 t
    have he := zero_degree_const T hc
    intro hz
    change MvPolynomial.coeff 0 T=0 at hz
    exact hne (by rw [he,hz,map_zero])
  · have hh : 0<h := Nat.pos_of_ne_zero h0
    obtain ⟨g,hG,hmax⟩ := maximal_grouping_exists T hne
    obtain ⟨Q,hQ⟩ := Eq15_product_dvd T hT.centerSym hT.five g hmax
    obtain ⟨hc,hz⟩ := grouped_residual_degree T hT g
    obtain ⟨hshape,_⟩ := Eq15_terminal_scalar g (restriction g T) Q hG hQ hc hz hh hT.allowed
    have hs : terminalShape h g := hshape
    obtain ⟨hg₀,hmax₀⟩ := canonical_grouping_nonzero T hT.centerSym g hs hG hmax
    let g₀ := canonicalGrouping k h
    obtain ⟨Q₀,hQ₀⟩ := Eq15_product_dvd T hT.centerSym hT.five g₀ hmax₀
    obtain ⟨hc₀,hz₀⟩ := grouped_residual_degree T hT g₀
    obtain ⟨_,c,hcn,he⟩ := Eq15_terminal_scalar g₀ (restriction g₀ T) Q₀ hg₀ hQ₀ hc₀ hz₀ hh hT.allowed
    have hF : Eq15Factor (s:=2*h) g₀≠0 := by intro hz; apply hg₀; rw [he,hz,mul_zero]
    have hD := detectorExp_nonzero (k:=k) (h:=h) hF
    change (if h=0 then MvPolynomial.coeff 0 T else
      MvPolynomial.coeff (detectorExp k h) (restriction g₀ T))≠0
    rw [if_neg h0,he,MvPolynomial.coeff_C_mul]
    exact mul_ne_zero hcn hD

end FQHEResearch.JainA02ResidualDetector
