import FQHEResearch.JainA02ActualSingletLink
import FQHEResearch.JainA02RelativeOrderExact

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02SingletRelative
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02ActualSingletRows
open FQHEResearch.JainA02ActualSingletLink
open FQHEResearch.JainActualPartial
open FQHEResearch.JainActualDifferentialProjection
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainUnshiftedProjected

theorem globalRaise_prod_zero {N : ℕ} {J : Type*} (S : Finset J) (f : J→P N)
    (h : ∀ j∈S,globalRaise (f j)=0) : globalRaise (∏ j∈S,f j)=0 := by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using globalRaise_C (N:=N) 1
  | @insert j S hj ih=>
    rw [Finset.prod_insert hj,globalRaise_mul,h j (Finset.mem_insert_self _ _),
      ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)),zero_mul,mul_zero,add_zero]

theorem globalRaise_pow_zero {N : ℕ} (f : P N) (hf : globalRaise f=0) (q : ℕ) :
    globalRaise (f^q)=0 := by
  induction q with
  | zero=>simpa using globalRaise_C (N:=N) 1
  | succ q ih=>rw [pow_succ,globalRaise_mul,ih,hf,zero_mul,mul_zero,add_zero]

theorem actual_vandermonde_singlet (t : ℕ) :
    globalRaise (particleComplexEquiv t (orderedVanderR (R:=ℂ) (t+1)))=0 := by
  unfold orderedVanderR
  simp only [map_prod,map_sub]
  apply globalRaise_prod_zero
  intro j _
  apply globalRaise_prod_zero
  intro i _
  have he (c : Row t) : particleComplexEquiv t (X c)=X (FQHEResearch.JainOrderedParticle.particleIndex c):=by
    simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply,FQHEResearch.JainOrderedParticle.particleEquiv] <;> rfl
  rw [he,he,globalRaise_diff]

/-- Actual native projected physical Jain polynomial is a
global raising invariant, proved directly from complete shell
row commutators, not imposed as a singlet assumption. -/
theorem actual_unshifted_raising_zero (t q : ℕ) (M : ℝ) :
    globalRaise (particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M)))=0 := by
  rw [actual_unshifted_operatorDet]
  apply physical_operatorDet_raising_zero _ _ (fullList_nodup _)
    (fun i=>by simp [fullList])
  exact globalRaise_pow_zero _ (actual_vandermonde_singlet t) q

noncomputable def zeroAnchor {N : ℕ} (o : Fin (N+1)) : P N→+*P N :=
  MvPolynomial.eval₂Hom C (fun i=>if i=o then 0 else X i)

theorem zeroAnchor_monomial {N : ℕ} (o : Fin (N+1)) (d : Fin (N+1)→₀ℕ) (r : ℂ) :
    zeroAnchor o (MvPolynomial.monomial d r)=if d o=0 then MvPolynomial.monomial d r else 0 := by
  classical
  unfold zeroAnchor
  rw [MvPolynomial.eval₂Hom_monomial]
  by_cases h : d o=0
  · rw [if_pos h,MvPolynomial.monomial_eq]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i≠o:=fun he=>by subst i; exact (Finsupp.mem_support_iff.mp hi) h
    simp [hne]
  · rw [if_neg h]
    have hh : o∈d.support:=Finsupp.mem_support_iff.mpr h
    have hz : ∏ i∈d.support,(if i=o then 0 else X i:P N)^d i=0 :=
      Finset.prod_eq_zero hh (by simp [h])
    change C r*(∏ i∈d.support,(if i=o then 0 else X i:P N)^d i)=0
    rw [hz,mul_zero]

theorem zeroAnchor_eq_of_partial_zero {N : ℕ} (o : Fin (N+1)) (f : P N) (h : chargedPartial o f=0) :
    zeroAnchor o f=f := by
  nth_rewrite 1 [MvPolynomial.as_sum f]
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  apply Finset.sum_congr rfl
  intro d hd
  rw [zeroAnchor_monomial,if_pos (derivative_zero_exponent o f h d (MvPolynomial.mem_support_iff.mp hd))]

theorem zeroAnchor_center_univ {N : ℕ} (o : Fin (N+1)) (f : P N) :
    zeroAnchor o (centerMap Finset.univ o f)=zeroAnchor o f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r=>simp [zeroAnchor,center_C]
  | add f g hf hg=>simp only [map_add,hf,hg]
  | mul_X f i hf=>
    rw [map_mul,map_mul,hf,map_mul,center_X]
    by_cases hi : i=o
    · simp [hi,zeroAnchor]
    · simp [hi,zeroAnchor]

/-- True globally raising-invariant polynomial equals its
anchor-zero restriction in simultaneously centered coordinates. -/
theorem global_center_zeroAnchor {N : ℕ} (o : Fin (N+1)) (f : P N) (h : globalRaise f=0) :
    centerMap Finset.univ o f=zeroAnchor o f := by
  have hd : chargedPartial o (centerMap Finset.univ o f)=0:=by
    rw [center_anchor_derivative _ _ (Finset.mem_univ o)]
    change centerMap Finset.univ o (globalRaise f)=0
    rw [h,map_zero]
  rw [← zeroAnchor_eq_of_partial_zero o _ hd,zeroAnchor_center_univ]

theorem uncenter_global_monomial_factor {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (d : Fin (N+1)→₀ℕ) (r : ℂ) (h : c≤subsetDegree (S.erase o) d) :
    uncenterMap Finset.univ o (MvPolynomial.monomial d r)∈relativeIdeal o S c := by
  classical
  obtain ⟨w,G,hG⟩:=monomial_factor (S.erase o) c d r h
  rw [hG,map_mul,map_prod]
  let w' : Fin c→{i // i∈S}:=fun j=>⟨(w j).val,(Finset.mem_erase.mp (w j).prop).2⟩
  have he : (∏ j,uncenterMap Finset.univ o (X (w j).val))=relativeGenerator o S w':=by
    unfold relativeGenerator
    apply Finset.prod_congr rfl
    intro j _
    rw [uncenter_X,if_pos ⟨Finset.mem_univ _, (Finset.mem_erase.mp (w j).prop).1⟩]
    rfl
  rw [he,mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w',rfl⟩)

/-- Crucial independent Eq11 origin bound → true relative
vanishing at arbitrary common cluster centers. Global raising
invariance comes from actual full-shell determinant above.
No local rotational invariance or relative order is assumed. -/
theorem origin_order_to_relative {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S)
    (f : P N) (hR : globalRaise f=0) (h : orderAtLeast S c f) :
    f∈relativeIdeal o S c := by
  classical
  have hf : f=uncenterMap Finset.univ o (zeroAnchor o f):=by
    rw [← global_center_zeroAnchor o f hR,center_inverse]
  rw [hf]
  nth_rewrite 1 [MvPolynomial.as_sum f]
  simp only [map_sum,zeroAnchor_monomial]
  apply Submodule.sum_mem
  intro d hd
  by_cases he : d o=0
  · rw [if_pos he]
    apply uncenter_global_monomial_factor
    have hdeg:=h d (MvPolynomial.mem_support_iff.mp hd)
    unfold subsetDegree at hdeg ⊢
    have hs:=Finset.sum_erase_add (s:=S) (f:=fun i=>d i) ho
    change (∑ i∈S.erase o,d i)+d o=∑ i∈S,d i at hs
    rw [he,add_zero] at hs
    rw [hs]
    exact hdeg
  · rw [if_neg he,map_zero]
    exact Ideal.zero_mem _

end FQHEResearch.JainA02SingletRelative
