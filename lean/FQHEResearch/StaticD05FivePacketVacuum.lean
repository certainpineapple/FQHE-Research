import FQHEResearch.StaticD05FivePacketBase
import FQHEResearch.StaticD04Ladder

/-! The cluster-separation direction is orthogonal to each internal
difference, and it has zero centre-of-mass component. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

private theorem lower_X_value (v : Axis 5) (i : Fin 5) :
    lower v (X i) = C (v i : ℂ) := by
  simp [lower_apply,pderiv_X,Pi.single_apply]

private theorem five_axis_same {A : Finset (Fin 5)} {e : Fin 5 × Fin 5}
    (he : e ∈ fiveInternal A) : fiveAxis A e.1 = fiveAxis A e.2 := by
  have h := (Finset.mem_filter.mp he).2.2
  by_cases hi : e.1 ∈ A
  · simp [fiveAxis, rawFiveAxis, hi, h.mp hi]
  · have hj : e.2 ∉ A := fun hj => hi (h.mpr hj)
    simp [fiveAxis, rawFiveAxis, hi,hj]

private theorem lower_vacuum_prod (v : Axis 5)
    (S : Finset (Fin 5 × Fin 5)) (f : Fin 5 × Fin 5 → P 5)
    (hf : ∀ e ∈ S, lower v (f e) = 0) :
    lower v (∏ e ∈ S, f e) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lower_apply]
  | @insert e S he ih =>
    rw [Finset.prod_insert he, lower_mul,
      hf e (Finset.mem_insert_self e S),
      ih (fun a ha => hf a (Finset.mem_insert_of_mem ha)),zero_mul,mul_zero,add_zero]

theorem five_packet_base_vacuum (A : Finset (Fin 5)) (l : ℕ) :
    lower (fiveAxis A) (fivePacketBase A l) = 0 := by
  unfold fivePacketBase
  apply lower_vacuum_prod
  intro e he
  rw [lower_pow,map_sub,lower_X_value,lower_X_value,five_axis_same he,sub_self,mul_zero]

private theorem relative_sum_degree (S : Finset (Fin 5)) (f : Fin 5 → P 5)
    (hf : ∀ i ∈ S, Relative 5 1 (f i)) : Relative 5 1 (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.zero (n := 5) 1)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem five_axis_linear_relative {A : Finset (Fin 5)} (hA : A.card = 3) :
    Relative 5 1 (linear (fiveAxis A)) := by
  have hz : (∑ i, C (fiveAxis A i : ℂ) : P 5) = 0 := by
    rw [← map_sum,← Complex.ofReal_sum,five_axis_balance hA] <;> simp
  have he : (∑ i : Fin 5, C (fiveAxis A i : ℂ) * (X i-X 0)) =
      linear (fiveAxis A) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero,linear]
  rw [← he]
  refine relative_sum_degree _ _ fun i _ => ?_
  simpa only [pow_one] using (relative_difference_pow (0 : Fin 5) i 1).scale
    (fiveAxis A i : ℂ)

end
end FQHEResearch.StaticD05
