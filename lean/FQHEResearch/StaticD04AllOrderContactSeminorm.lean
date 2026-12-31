import FQHEResearch.StaticD04AllOrderFiveProjectEnergy
import FQHEResearch.StaticD05JointActualFormAttainment

/-! A finite sum of square physical row norms is a seminorm after
taking its square root. No strictness of the contact matrix assumed. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem rowMass_sqrt_triangle {E : Type*} [AddCommMonoid E]
    {ι : Type*} [Fintype ι] (R : ι → E → P s)
    (hR : ∀ i x y,R i (x+y)=R i x+R i y) (x y : E) :
    Real.sqrt (∑ i,‖R i (x+y)‖^2)≤
      Real.sqrt (∑ i,‖R i x‖^2)+Real.sqrt (∑ i,‖R i y‖^2) := by
  let A : ℝ := ∑ i,‖R i x‖^2
  let B : ℝ := ∑ i,‖R i y‖^2
  let C : ℝ := ∑ i,‖R i x‖*‖R i y‖
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hB : 0≤B := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hC : C≤Real.sqrt A*Real.sqrt B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i=>‖R i x‖) (fun i=>‖R i y‖)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  have H : (∑ i,‖R i (x+y)‖^2)≤A+B+2*C := by
    calc
      _ ≤ ∑ i,(‖R i x‖+‖R i y‖)^2 := Finset.sum_le_sum fun i _=>by
        rw [hR]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = _ := by
        unfold A B C
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _=>by ring
  change _ ≤ (Real.sqrt A+Real.sqrt B)^2
  nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]

theorem all_contact_sqrt_triangle {i j : Fin s} (hne : i≠j) (p : ℕ) (F G : Wave s) :
    Real.sqrt (contact i j p (F+G))≤Real.sqrt (contact i j p F)+Real.sqrt (contact i j p G) := by
  simp only [all_contact_mass hne,Four.mass]
  exact rowMass_sqrt_triangle (fun z F=>allWeightedRow p i j z F) (fun z x y=>map_add _ _ _) F G

theorem all_contact_continuous_of_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E→ₗ[ℂ] Wave s)
    {p : ℕ} {i j : Fin s} (hne : i≠j) :
    Continuous (fun x:E=>contact i j p (L x)) := by
  simp_rw [all_contact_mass hne,Four.mass]
  refine continuous_finset_sum _ fun z _=> ?_
  exact (((allWeightedRow p i j z).comp L).continuous_of_finiteDimensional.norm.pow 2)

end
end FQHEResearch.StaticD05
