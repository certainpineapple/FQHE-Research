import FQHEResearch.StaticD04SharpProjectionGram

namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
noncomputable section
variable {I R E : Type*} [Fintype I] [Fintype R] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem row_family_gram_upper (ε : ℝ) (he : 0≤ε) (F : I→R→E)
    (hF : ∀ r,Separated ε (fun i=>F i r)) :
    mass (fun r=>∑ i,F i r)≤(1+((Fintype.card I:ℝ)-1)*ε)*∑ i,mass (F i) := by
  unfold mass
  rw [Finset.sum_comm (f:=fun i r=>‖F i r‖^2),Finset.mul_sum]
  refine Finset.sum_le_sum fun r _=>?_
  have H:=(abs_le.mp (sharp_gram_error ε he (fun i=>F i r) (hF r))).2
  unfold mass at H
  linarith

theorem row_family_sum_upper (F : I→R→E) :
    mass (fun r=>∑ i,F i r)≤(Fintype.card I:ℝ)*∑ i,mass (F i) := by
  unfold mass
  rw [Finset.sum_comm (f:=fun i r=>‖F i r‖^2),Finset.mul_sum]
  refine Finset.sum_le_sum fun r _=>?_
  have H:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun i=>F i r)) 2
  refine H.trans ?_
  have J:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I=>(1:ℝ)) (fun i=>‖F i r‖)
  simpa [Finset.card_univ] using J

theorem row_mass_triangle (F G : R→E) :
    mass (fun r=>F r+G r)≤(Real.sqrt (mass F)+Real.sqrt (mass G))^2 := by
  have hC : ∑ r,‖F r‖*‖G r‖≤Real.sqrt (mass F)*Real.sqrt (mass G) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mass_nonneg F),Real.sq_sqrt (mass_nonneg G)]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r=>‖F r‖) (fun r=>‖G r‖)
  have H : mass (fun r=>F r+G r)≤∑ r,(‖F r‖+‖G r‖)^2 :=
    Finset.sum_le_sum fun r _=>pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  refine H.trans ?_
  simp only [add_sq,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  rw [Real.sq_sqrt (mass_nonneg F),Real.sq_sqrt (mass_nonneg G)]
  change mass F+2*(∑ r,‖F r‖*‖G r‖)+mass G ≤
    mass F+2*(Real.sqrt (mass F)*Real.sqrt (mass G))+mass G
  linarith

end
end FQHEResearch.StaticD05.Four
