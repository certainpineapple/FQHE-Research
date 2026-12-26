import FQHEResearch.JainA02SingletRelative
import FQHEResearch.JainActualSubsetDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02ActualSingletRows
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainRowSaturation

theorem order_sum {N : ℕ} {J : Type*} (S : Finset (Fin (N+1))) (c : ℕ) (T : Finset J)
    (f : J→P N) (hf : ∀ j∈T,orderAtLeast S c (f j)) : orderAtLeast S c (∑ j∈T,f j) := by
  classical
  induction T using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty]; exact order_zero _ _
  | @insert j T hj ih=>
    rw [Finset.sum_insert hj]
    exact order_add _ _ _ _ (hf j (Finset.mem_insert_self _ _)) (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))

theorem renamed_exp_eval {t : ℕ} (d : Row t→₀ℕ) (i : Fin (2*(t+1))) :
    Finsupp.mapDomain (particleEquiv (t+1)) d i=d ((particleEquiv (t+1)).symm i) := by
  obtain ⟨j,rfl⟩:=(particleEquiv (t+1)).surjective i
  rw [Equiv.symm_apply_apply]
  exact Finsupp.mapDomain_apply (particleEquiv (t+1)).injective d j

theorem native_term_origin {t q : ℕ} (M : ℝ) (S : Finset (Fin (2*t+1+1)))
    (π : Fin q→Equiv.Perm (Row t)) (σ : Equiv.Perm (Row t)) :
    orderAtLeast S (subsetMinimum q S.card-S.card)
      (particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom
        (MvPolynomial.monomial (exponentVector (unshiftedOutput π σ)) (termWeight M π σ)))) := by
  classical
  by_cases hw : termWeight M π σ=0
  · simp [hw]; exact order_zero _ _
  have hs (i : Row t) : 1≤shiftedOutput π σ i:=by
    by_contra h
    exact hw (termWeight_zero_of_shifted_zero M π σ i (by omega))
  let S' : Finset (Row t):=S.map (particleEquiv (t+1)).symm.toEmbedding
  have hcard : S'.card=S.card:=by simp [S']
  have hmin:=matching_subset_degree S' π σ (shiftedOutput π σ) (fun _=>rfl)
  have hsum : (∑ i∈S',shiftedOutput π σ i)=(∑ i∈S',unshiftedOutput π σ i)+S'.card:=by
    have he (i : Row t) : shiftedOutput π σ i=unshiftedOutput π σ i+1:=by
      unfold unshiftedOutput
      have h:=hs i
      omega
    simp_rw [he,Finset.sum_add_distrib]
    simp
  rw [hsum,hcard] at hmin
  unfold particleComplexEquiv
  rw [MvPolynomial.map_monomial,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_monomial]
  intro d hd
  have he : d=Finsupp.mapDomain (particleEquiv (t+1)) (exponentVector (unshiftedOutput π σ)):=by
    by_contra h
    rw [MvPolynomial.coeff_monomial] at hd
    simp [h,Ne.symm h] at hd
    exact h hd.1.symm
  rw [he]
  have hdeg : subsetDegree S (Finsupp.mapDomain (particleEquiv (t+1)) (exponentVector (unshiftedOutput π σ)))=
      ∑ i∈S',unshiftedOutput π σ i := by
    unfold subsetDegree S'
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = exponentVector (unshiftedOutput π σ) ((particleEquiv (t+1)).symm i) :=
        renamed_exp_eval (t:=t) _ i
      _ = _ := rfl
  rw [hdeg]
  omega

theorem actual_native_origin {t q : ℕ} (M : ℝ) (S : Finset (Fin (2*t+1+1))) :
    orderAtLeast S (subsetMinimum q S.card-S.card)
      (particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))) := by
  unfold unshiftedProjectedPolynomial
  simp only [map_sum]
  apply order_sum
  intro π _
  apply order_sum
  intro σ _
  exact native_term_origin M S π σ

/-- Exact actual native q-cluster lower bound at arbitrary
common center, obtained from original determinant terms and
the proven global singlet derivative, no new assumption. -/
theorem actual_native_relative {t q : ℕ} (M : ℝ) (S : Finset (Fin (2*t+1+1)))
    (o : Fin (2*t+1+1)) (ho : o∈S) :
    particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))∈
      relativeIdeal o S (subsetMinimum q S.card-S.card) :=
  origin_order_to_relative S o ho _ (actual_unshifted_raising_zero t q M) (actual_native_origin M S)

def physicalCut (q k : ℕ) : ℕ :=
  if k=2 then q-1 else if k=3 then 3*q-1 else if k=4 then 6*q else if k=5 then 10*q+1 else 15*q+3

theorem cut_exact (q k : ℕ) (hq : 0<q) (hk : 2≤k) (hk' : k≤6) :
    subsetMinimum q k-k=physicalCut q k := by
  interval_cases k <;> simp [subsetMinimum,physicalCut,shiftedRow,Finset.sum_range_succ] <;> omega

/-- Original Eq11/12 exact threshold values (including the
six-particle channel s=15q+3) for every actual cluster. -/
theorem actual_native_cluster {t q : ℕ} (hq : 0<q) (M : ℝ) (S : Finset (Fin (2*t+1+1)))
    (o : Fin (2*t+1+1)) (ho : o∈S) (hk : 2≤S.card) (hk' : S.card≤6) :
    particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))∈
      relativeIdeal o S (physicalCut q S.card) := by
  rw [← cut_exact q S.card hq hk hk']
  exact actual_native_relative M S o ho

end FQHEResearch.JainA02NativeClusterOrder
