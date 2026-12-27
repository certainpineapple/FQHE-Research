import FQHEResearch.JainA05RankStabilityDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Paper I, §11. The homogeneous part U_{s,t} is an intersection
in the actual s-variable polynomial ring, with s=q+1. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {q : ℕ}

noncomputable def Ugrade (q p t : ℕ) : Submodule ℂ (P q) :=
  U q p ⊓ homogeneousSubmodule (Fin (q+1)) ℂ t

theorem degree_eq_sum {I : Type*} [Fintype I] (d : I →₀ ℕ) :
    d.degree = ∑ i, d i := by
  unfold Finsupp.degree
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  exact Finsupp.not_mem_support_iff.mp hi

theorem localDet_grade (p t : ℕ) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i))
    (ht : homogeneousComponent t (localDet p r) ≠ 0) :
    (∑ i, w i) + p*(q+1).choose 2 = t+(q+1) := by
  by_contra h
  apply ht
  refine homogeneousComponent_eq_zero' t _ fun d hd => ?_
  intro he
  have hm := localDet_coeff_grade p r w hr d (MvPolynomial.mem_support_iff.mp hd)
  rw [← degree_eq_sum,he] at hm
  exact h hm

theorem localDet_component_eq (p t : ℕ) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i))
    (ht : homogeneousComponent t (localDet p r) ≠ 0) :
    homogeneousComponent t (localDet p r) = localDet p r := by
  have hg := localDet_grade p t r w hr ht
  apply MvPolynomial.ext
  intro d
  rw [coeff_homogeneousComponent]
  split_ifs with he
  · rfl
  · symm
    by_contra hd
    have hm := localDet_coeff_grade p r w hr d hd
    rw [← degree_eq_sum] at hm
    exact he (Nat.add_right_cancel (hm.symm.trans hg))

theorem localDet_component_mem (p t : ℕ) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, RowGrade (r i) (w i)) :
    homogeneousComponent t (localDet p r) ∈ Ugrade q p t := by
  refine ⟨?_, homogeneousComponent_mem _ _⟩
  by_cases h : homogeneousComponent t (localDet p r) = 0
  · rw [h]
    exact Submodule.zero_mem _
  · rw [localDet_component_eq p t r w hr h]
    exact localDet_mem p r

end FQHEResearch.JainA05RankStability.Exterior
