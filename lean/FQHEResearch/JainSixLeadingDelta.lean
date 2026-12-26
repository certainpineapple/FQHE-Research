import FQHEResearch.JainSixLeadingProduct
import FQHEResearch.JainVandermondeFactorization

open scoped BigOperators
namespace FQHEResearch.JainSixLeadingDelta
open FQHEResearch.JainSixLeadingProduct
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainVandermondeMinimum
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainProjectedCoefficient

/-- A single ordered edge's contribution to the first-six
minimum. Only crossing inner→outer edges lose their earlier
variable; inner-inner and outer-outer remain literal differences. -/
noncomputable def edgeLead {n : ℕ} (j : ℕ) (e : FullEdge n) : Poly n :=
  if exponentLabel e.val.1<j ∧ ¬ exponentLabel e.val.2<j
  then MvPolynomial.X e.val.2 else fullEdgeFactor e

def edgeDegree {n : ℕ} (j : ℕ) (e : FullEdge n) : ℕ :=
  if exponentLabel e.val.2<j then 1 else 0

theorem edgeLead_component {n : ℕ} (j : ℕ) (e : FullEdge n) :
    component (orderedDegree j) (edgeDegree j e) (fullEdgeFactor e)=edgeLead j e := by
  classical
  rcases e with ⟨⟨a,b⟩,hab⟩
  change exponentLabel a < exponentLabel b at hab
  have hne : a≠b := by intro he; rw [he] at hab; omega
  have hsingle := single_ne_of_ne a b hne
  apply MvPolynomial.ext
  intro d
  change MvPolynomial.coeff d
    (component (orderedDegree j) (if exponentLabel b<j then 1 else 0) (difference a b)) =
    MvPolynomial.coeff d (if exponentLabel a<j ∧ ¬ exponentLabel b<j then MvPolynomial.X b else difference a b)
  rw [coeff_component,difference_coeff]
  by_cases hb : exponentLabel b<j
  · have ha : exponentLabel a<j := by omega
    simp only [hb,if_true,not_true,and_false,if_false,difference_coeff]
    by_cases hdb : d=Finsupp.single b 1
    · subst d
      simp [orderedDegree_single,hb]
    · by_cases hda : d=Finsupp.single a 1
      · subst d
        simp [orderedDegree_single,ha]
      · simp [hdb,hda]
  · by_cases ha : exponentLabel a<j
    · rw [if_neg hb]
      have hc : exponentLabel a<j ∧ ¬exponentLabel b<j := ⟨ha,hb⟩
      rw [if_pos hc]
      rw [MvPolynomial.X,MvPolynomial.coeff_monomial]
      by_cases hdb : d=Finsupp.single b 1
      · subst d
        simp [orderedDegree_single,hb,Ne.symm hsingle,hsingle]
      · by_cases hda : d=Finsupp.single a 1
        · subst d
          simp [orderedDegree_single,ha,hsingle,Ne.symm hsingle]
        · simp [hdb,hda,Ne.symm hdb,Ne.symm hda]
    · simp only [ha,hb,if_false,false_and,difference_coeff]
      by_cases hdb : d=Finsupp.single b 1
      · subst d
        simp [orderedDegree_single,hb]
      · by_cases hda : d=Finsupp.single a 1
        · subst d
          simp [orderedDegree_single,ha]
        · simp [hdb,hda]

theorem component_prod_min {n : ℕ} {I : Type*} [DecidableEq I]
    (D : Exponent n→ℕ) (hadd : ∀ a b,D (a+b)=D a+D b) (h0 : D 0=0)
    (S : Finset I) (c : I→ℕ) (P : I→Poly n)
    (hP : ∀ i∈S,exactBound D false (c i) (P i)) :
    component D (∑ i∈S,c i) (∏ i∈S,P i)=∏ i∈S,component D (c i) (P i) := by
  induction S using Finset.induction_on with
  | empty => simp [component_one D h0]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    have hS : ∀ j∈S,exactBound D false (c j) (P j) := fun j hj=>hP j (Finset.mem_insert_of_mem hj)
    rw [component_mul_min D hadd _ _ _ _ (hP i (Finset.mem_insert_self _ _)).1
      (exactBound_prod_grade D hadd h0 false S c P hS).1,ih hS]

/-- All genuine ordered differences have their actual minimum
grade, by prior accepted difference and ordered prefix lemmas. -/
theorem edge_min {n : ℕ} (j : ℕ) (e : FullEdge n) :
    exactBound (orderedDegree j) false (edgeDegree j e) (fullEdgeFactor e) :=
  ordered_difference_min j e.val.1 e.val.2 e.prop

theorem leadingDelta_edges (n : ℕ) (hn : 3≤n) :
    component (orderedDegree 6) 15 (orderedVandermonde n)=
      ∏ e : FullEdge n,edgeLead 6 e := by
  classical
  have hfull : orderedVandermonde n=∏ e : FullEdge n,fullEdgeFactor e := by
    rw [← (orderedEdgeEquiv n).prod_comp,Fintype.prod_sigma]
    rfl
  have hv := orderedVander_odd_even_minimum n 1 6 (by omega)
  have hv' : exactBound (orderedDegree 6) false 15 (orderedVandermonde n) := by
    simpa [Finset.sum_range_succ] using hv
  have he := exactBound_prod_grade (orderedDegree 6) (orderedDegree_add 6)
    (by simp [orderedDegree]) false Finset.univ (edgeDegree (n:=n) 6) fullEdgeFactor
      (fun e _=>edge_min 6 e)
  rw [← hfull] at he
  obtain ⟨d,hd,hde⟩ := he.2
  obtain ⟨v,hv,hve⟩ := hv'.2
  have h1 := hv'.1 d hd
  have h2 := he.1 v hv
  change 15≤orderedDegree 6 d at h1
  change (∑ e : FullEdge n,edgeDegree 6 e)≤orderedDegree 6 v at h2
  have hsum : (∑ e : FullEdge n,edgeDegree 6 e)=15 := by omega
  rw [← hsum,hfull,component_prod_min _ (orderedDegree_add 6) (by simp [orderedDegree])
    Finset.univ (edgeDegree (n:=n) 6) fullEdgeFactor (fun e _=>edge_min 6 e)]
  simp_rw [edgeLead_component]

/-- Explicit true Δ_6 factor lifted to first six variables. -/
noncomputable def innerDelta (n : ℕ) : Poly n :=
  ∏ e : FullEdge n,if exponentLabel e.val.2<6 then fullEdgeFactor e else 1

/-- Explicit external factor: outside-outside differences and
crossing later-variable monomials, with NO internal variable. -/
noncomputable def outerDeltaLead (n : ℕ) : Poly n :=
  ∏ e : FullEdge n,if exponentLabel e.val.2<6 then 1 else edgeLead 6 e

theorem leadingDelta_inner_outer (n : ℕ) (hn : 3≤n) :
    component (orderedDegree 6) 15 (orderedVandermonde n)=innerDelta n*outerDeltaLead n := by
  classical
  rw [leadingDelta_edges n hn]
  unfold innerDelta outerDeltaLead
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : exponentLabel e.val.2<6
  · have ha : exponentLabel e.val.1<6 := by have he:=e.prop; omega
    simp [edgeLead,h,ha]
  · simp [h]

end FQHEResearch.JainSixLeadingDelta
