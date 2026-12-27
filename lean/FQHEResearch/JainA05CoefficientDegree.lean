import FQHEResearch.JainA05DetectorSplit
import FQHEResearch.JainA05RankStabilityGrade
import FQHEResearch.JainA02FluxBasis

/-! Paper I, §§11–12. Fixing all spectator exponents preserves the
per-coordinate flux cap and subtracts their sum from the degree. -/

open MvPolynomial
namespace FQHEResearch.JainA05CoefficientDegree
open JainA02RelativeIdeal JainA02FluxBasis JainA05RankStability.Exterior
open JainA05Detector

variable {N u q M : ℕ}

theorem join_exponents (e : Split N u q) (a : Exp u) (b : Exp q) (F : P N) :
    ∃ d : Exp N, coeff d F = coeff b (coefficient e a F) ∧
      (∀ i, d (inIdx e i) = b i) ∧ d.degree = a.degree + b.degree := by
  let d := Finsupp.mapDomain (outIdx e) a + Finsupp.mapDomain (inIdx e) b
  obtain ⟨ha,hb⟩ := (split_exp e a b d).mp rfl
  refine ⟨d,?_,?_,?_⟩
  · rw [coeff_separate e d,← ha,← hb]
  · intro i
    exact (DFunLike.congr_fun hb i).symm
  · rw [degree_eq_sum,degree_eq_sum,degree_eq_sum,← Equiv.sum_comp e.symm (fun i => d i),
      Fintype.sum_sum_type]
    change (∑ i, restrictExp (outIdx e) d i) + ∑ i, restrictExp (inIdx e) d i = _
    rw [← ha,← hb]

theorem coefficient_flux (e : Split N u q) (a : Exp u) (F : FluxSpace N M) :
    coefficient e a F.val ∈ FluxSpace q M := by
  intro i
  rw [degreeOf_le_iff]
  intro b hb
  obtain ⟨d,hd,hi,_⟩ := join_exponents e a b F.val
  rw [← hi i]
  exact (monomial_le_degreeOf _ (mem_support_iff.mpr (hd ▸ mem_support_iff.mp hb))).trans
    (F.prop (inIdx e i))

theorem coefficient_homogeneous (e : Split N u q) (a : Exp u) {F : P N}
    (hf : IsHomogeneous F M) : IsHomogeneous (coefficient e a F) (M-a.degree) := by
  intro b hb
  obtain ⟨d,hd,_,he⟩ := join_exponents e a b F
  have hv := hf (show coeff d F ≠ 0 by rw [hd]; exact hb)
  have hd' : d.degree = M := (congrFun Finsupp.degree_eq_weight_one d).trans hv
  apply (congrFun Finsupp.degree_eq_weight_one b).symm.trans
  omega

end FQHEResearch.JainA05CoefficientDegree
