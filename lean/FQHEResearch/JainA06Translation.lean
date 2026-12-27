import FQHEResearch.JainA06Grade
import FQHEResearch.JainA05RankStabilityHighest
import FQHEResearch.JainA01LocalStatistics

/-! §13. Common translations and homogeneous scaling. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02HighestWeightDegree JainA02GlobalRaise JainA05RankStability
open JainA01LocalStatistics

variable {k d : ℕ} {f : P k}

theorem scaled_eval (hd : IsHomogeneous f d) (z : Fin (k+1) → ℂ) (c : ℂ) :
    eval (fun i => c * z i) f = c^d * eval z f := by
  conv_lhs => rw [as_sum f]
  conv_rhs => rw [as_sum f]
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a.degree = d := by
    exact (congrFun Finsupp.degree_eq_weight_one a).trans (hd (mem_support_iff.mp ha))
  rw [eval_monomial,eval_monomial,← he]
  simp only [Finsupp.prod,Finsupp.degree,Finsupp.sum,mul_pow,Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  ring

theorem translated (hr : globalRaise f = 0) : TranslationInvariant f :=
  invariant_of_raising (by
    simpa only [globalRaise,clusterRaise,vectorField,pow_zero,one_mul] using hr)

theorem two_values (hr : globalRaise f = 0) (hd : IsHomogeneous f d)
    (ρ : Fin (k+1) → Fin 2) (z : Fin 2 → ℂ) :
    eval z (rename ρ f) = (z 1-z 0)^d * eval ![0,1] (rename ρ f) := by
  rw [eval_rename,eval_rename,← translated hr _ (z 0),← scaled_eval hd]
  congr 2
  funext i
  simp only [Function.comp_apply]
  generalize ρ i = j
  fin_cases j <;> simp

theorem partial_constant (hd : IsHomogeneous f 1) (i : Fin (k+1)) :
    ∃ a, chargedPartial i f = C a := by
  by_cases h : chargedPartial i f = 0
  · exact ⟨0,by rw [h,map_zero]⟩
  have hi : IsHomogeneous (X i * chargedPartial i f) 1 := by
    have hg : IsHomogeneous (vectorField {i} 1 f) 1 := by
      intro a ha
      rw [vector_euler_coeff] at ha
      exact hd (right_ne_zero_of_mul ha)
    simpa [vectorField] using hg
  obtain ⟨m,hm,hg⟩ := homogeneous_division hi (mul_ne_zero (X_ne_zero _) h)
    (isHomogeneous_X _ _)
  exact homogeneous_constant (show IsHomogeneous (chargedPartial i f) 0 by
    rwa [show m = 0 by omega] at hg)

theorem no_symmetric_linear (hr : globalRaise f = 0)
    (hs : ∀ σ : Equiv.Perm (Fin (k+1)), rename σ f = f)
    (hd : IsHomogeneous f 1) : f = 0 := by
  obtain ⟨a,ha⟩ := partial_constant hd 0
  have he (i : Fin (k+1)) : chargedPartial i f = C a := by
    have he := partial_perm_covariant (Equiv.swap 0 i) 0 f
    rwa [hs,Equiv.swap_apply_left,ha,rename_C] at he
  have hz : C ((k+1:ℕ):ℂ) * C a = (0 : P k) := by
    simpa [globalRaise,clusterRaise,vectorField,he,nsmul_eq_mul] using hr
  have hc := (mul_eq_zero.mp hz).resolve_left (by
    intro h
    have hh := congrArg (eval fun _ => (0:ℂ)) h
    rw [eval_C,map_zero] at hh
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hh)
  have hv : vectorField Finset.univ 1 f = 0 := by simp [vectorField,he,hc]
  ext a'
  by_cases ha' : coeff a' f = 0
  · simp [ha']
  have hh : subsetDegree Finset.univ a' = 1 :=
    (JainA05RankStability.Exterior.degree_eq_sum a').symm.trans
      ((congrFun Finsupp.degree_eq_weight_one a').trans (hd ha'))
  have h := vector_euler_coeff Finset.univ f a'
  simpa [hv,hh] using h.symm

end FQHEResearch.JainA06
