import FQHEResearch.JainA06Slices
import FQHEResearch.JainA02SingletRelative
import FQHEResearch.JainA05RankStabilityGrade

/-! §13. Homogeneous degrees and exact division in the polynomial model. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02HighestWeightDegree JainA02PhysicalSU2 JainA02GlobalRaise
open JainA02PhysicalDelta JainA02DeltaRelativeMinimum JainA02SingletRelative
open JainA05RankStability.Exterior

variable {I : Type} {n d k M : ℕ}

theorem homogeneous_division {f g : MvPolynomial I ℂ}
    (h : IsHomogeneous (f*g) n) (hn : f*g ≠ 0) (hd : IsHomogeneous f d) :
    ∃ m, n = d+m ∧ IsHomogeneous g m := by
  classical
  have he : f*g = ∑ i ∈ Finset.range (g.totalDegree+1),
      homogeneousComponent n (f * homogeneousComponent i g) := by
    rw [← map_sum,← Finset.mul_sum,sum_homogeneousComponent,
      homogeneousComponent_of_mem (show f*g ∈ homogeneousSubmodule I ℂ n from h), if_pos rfl]
  have ht (i) : homogeneousComponent n (f * homogeneousComponent i g) =
      if n = d+i then f * homogeneousComponent i g else 0 :=
    homogeneousComponent_of_mem (hd.mul (homogeneousComponent_isHomogeneous i g))
  simp_rw [ht] at he
  have hdn : d ≤ n := by
    by_contra hl
    exact hn (he.trans (Finset.sum_eq_zero fun i _ => if_neg (by omega)))
  rw [Finset.sum_eq_single (n-d),if_pos (by omega)] at he
  · have hg := mul_left_cancel₀ (left_ne_zero_of_mul hn) he
    exact ⟨n-d,by omega,hg.symm ▸ homogeneousComponent_isHomogeneous (n-d) g⟩
  · intro i _ hi
    exact if_neg (by omega)
  · intro hmiss
    have hm : g.totalDegree < n-d := by simp at hmiss; omega
    rw [homogeneousComponent_eq_zero _ _ hm,mul_zero,ite_self]

theorem homogeneous_constant {f : MvPolynomial I ℂ} (h : IsHomogeneous f 0) :
    ∃ a, f = C a := by
  exact ⟨_,totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le)⟩

theorem Delta_grade (k a : ℕ) : IsHomogeneous (Delta k ^ a) ((k+1).choose 2 * a) := by
  apply IsHomogeneous.pow
  unfold Delta
  have hc : Fintype.card (JainA02Eq14Factors.Edge k) = (k+1).choose 2 := by
    simpa using internal_edge_card (Finset.univ : Finset (Fin (k+1)))
  simpa [hc] using IsHomogeneous.prod Finset.univ
    (fun e : JainA02Eq14Factors.Edge k => JainDifferencePrime.difference (R:=ℂ) e.val.1 e.val.2)
    (fun _ => 1) (fun _ _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))

theorem Delta_raising (k a : ℕ) : globalRaise (Delta k ^ a) = 0 := by
  apply globalRaise_pow_zero
  apply globalRaise_prod_zero
  intro e _
  exact globalRaise_diff _ _

theorem weight_grade (f : FluxSpace k M) :
    zFlux Finset.univ f = weightAt (N:=k) M Finset.univ n • f ↔ IsHomogeneous f.val n := by
  constructor
  · intro hz
    have he := congrArg (fun g : FluxSpace k M => g.val) hz
    change clusterTwiceZ M Finset.univ f.val = weightAt (N:=k) M Finset.univ n • f.val at he
    rw [Algebra.smul_def] at he
    intro d hd
    apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
    rw [degree_eq_sum]
    exact euler_eigen_degree _ _ _ (angular_euler_deficit _ _ _ _ he) d hd
  · intro h
    have he : vectorField Finset.univ 1 f.val = C (n:ℂ) * f.val := by
      ext d
      rw [vector_euler_coeff,coeff_C_mul]
      by_cases hd : coeff d f.val = 0
      · simp [hd]
      · rw [show subsetDegree Finset.univ d = n from (degree_eq_sum d).symm.trans ((congrFun Finsupp.degree_eq_weight_one d).trans (h hd))]
    apply Subtype.ext
    change clusterTwiceZ M Finset.univ f.val = weightAt (N:=k) M Finset.univ n • f.val
    rw [clusterTwiceZ,he,Algebra.smul_def,algebraMap_eq,weightAt,map_sub,map_mul]
    ring

end FQHEResearch.JainA06
