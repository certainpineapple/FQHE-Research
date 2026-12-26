import FQHEResearch.JainActualSubsetDegree
import FQHEResearch.JainOrderedGrades
import FQHEResearch.JainParticleMaxGrade
import FQHEResearch.JainUnshiftedProjected
import FQHEResearch.JainElectronicGlobalChain
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor

def orderedSubset (n j : ℕ) : Finset (Fin n × Bool) :=
  Finset.univ.filter (fun c=>exponentLabel c<j)

theorem orderedSubset_card (n j : ℕ) (hj : j≤2*n) :
    (orderedSubset n j).card=j := by
  classical
  let e : Fin j ↪ (Fin n × Bool) :=
    ⟨fun x => particleAt (Fin.castLE hj x),fun a b hab =>
      Fin.ext (congrArg (fun i : Fin (2*n) => i.val)
        ((particleEquiv n).symm.injective hab))⟩
  have he : orderedSubset n j=Finset.univ.map e := by
    ext c
    simp only [orderedSubset,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hc
      refine ⟨⟨exponentLabel c,hc⟩,?_⟩
      change particleAt (particleIndex c)=c
      exact particleAt_index c
    · rintro ⟨a,ha⟩
      have hh := congrArg exponentLabel ha
      have hidx := congrArg Fin.val (particleIndex_at (Fin.castLE hj a))
      change exponentLabel (particleAt (Fin.castLE hj a))=exponentLabel c at hh
      change exponentLabel (particleAt (Fin.castLE hj a))=a.val at hidx
      have ha' := a.isLt
      omega
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- Actual ordered prefix coefficient minimum for every number of
particles, including odd, directly from accepted original subset
minimum. -/
theorem actual_ordered_minimum (n q : ℕ) (M : ℝ) (j : ℕ) (hj : j≤2*n) :
    degreeBound (orderedDegree j) false (subsetMinimum q j)
      (shiftedProjectedPolynomial n q M) := by
  intro d hd
  have he : exponentVector (fun c=>d c)=d := by ext c; rfl
  have hnon : MvPolynomial.coeff (exponentVector (fun c=>d c))
      (shiftedProjectedPolynomial n q M)≠0 := by rw [he]; exact hd
  have h := actual_coeff_subset_degree n q M (fun c=>d c) (orderedSubset n j) hnon
  rw [orderedSubset_card n j hj] at h
  change subsetMinimum q j≤orderedDegree j d
  unfold orderedDegree
  rw [← Finset.sum_filter]
  exact h

theorem inputExponent_max {n q : ℕ} (π : Fin q → Equiv.Perm (Fin n × Bool))
    (c : Fin n × Bool) : inputExponent π c≤q*(2*n-1) := by
  have he (f : Fin q) : exponentLabel (π f c)≤2*n-1 := by
    have hi := (particleIndex (π f c)).isLt
    change exponentLabel (π f c)<2*n at hi
    omega
  unfold inputExponent
  calc
    (∑ f : Fin q, exponentLabel (π f c)) ≤ ∑ _f : Fin q, (2*n-1) := Finset.sum_le_sum (fun f _=>he f)
    _ = _ := by simp [nsmul_eq_mul]

/-- A nonzero physical coefficient must contain at least one
matching term of nonzero physical weight. -/
theorem actual_nonzero_matching_term (n q : ℕ) (M : ℝ)
    (d : Exponent n) (hd : MvPolynomial.coeff d (shiftedProjectedPolynomial n q M)≠0) :
    ∃ (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool)),
      (∀ c,shiftedOutput π σ c=d c) ∧ termWeight M π σ≠0 := by
  classical
  have he : exponentVector (fun c=>d c)=d := by ext c; rfl
  by_contra hn
  apply hd
  rw [← he,shiftedProjected_coeff]
  apply Finset.sum_eq_zero
  intro π _
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hm : ∀ c,shiftedOutput π σ c=d c
  · rw [if_pos hm]
    change termWeight M π σ=0
    by_contra hw
    exact hn ⟨π,σ,hm,hw⟩
  · rw [if_neg hm]

/-- Maximum physical shifted output exponent is M_q+1. The
apparently possible degree M_q+2 is killed by the actual highest
bar-u row's zero weight. This is the literal finite polynomial
upper bound needed for right endpoint invariance. -/
theorem actual_coordinate_max (n q : ℕ) (hn : 0<n) (c : Fin n × Bool) :
    degreeBound (coordinateDegree c) true (q*(2*n-1)+n-1)
      (shiftedProjectedPolynomial n q (physicalM n q)) := by
  intro d hd
  obtain ⟨π,σ,hm,hw⟩ := actual_nonzero_matching_term n q (physicalM n q) d hd
  change d c≤q*(2*n-1)+n-1
  have ha := inputExponent_max π c
  have hr : (rowLabel (σ c)).val≤n := Nat.le_of_lt_succ (rowLabel (σ c)).isLt
  have hdeg := hm c
  unfold shiftedOutput at hdeg
  by_contra hnmax
  have hea : inputExponent π c=q*(2*n-1) := by omega
  have her : (rowLabel (σ c)).val=n := by omega
  have hzero : physicalWeight (physicalM n q)
      (fun i => (inputExponent π i : ℝ)) (σ c) c=0 := by
    rcases he : σ c with ⟨i,b⟩
    rw [he] at her
    have hi := i.isLt
    cases b
    · have hh : i.val=n := by simpa [rowLabel] using her
      omega
    · have hh : i.val+1=n := by simpa [rowLabel] using her
      have hhR : (i.val : ℝ)+1=(n : ℝ) := by exact_mod_cast hh
      simp only [physicalWeight,Matrix.of_apply,Prod.fst,Prod.snd,if_pos rfl,if_true,hea]
      unfold physicalM
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*n)]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith
  have hz : (∏ i,physicalWeight (physicalM n q)
      (fun c => (inputExponent π c : ℝ)) (σ i) i)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) hzero
  exact hw (by simp [termWeight,hz])

end FQHEResearch.JainActualProjectedExtrema
