import FQHEResearch.StaticD05Multiplicity

/-! Equality of the labelled D.2 integral and the four-channel
oscillator expression on every lift, with the original parity rule. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01
noncomputable section

theorem order_one (f : ℕ → ℕ → ℝ) :
    (∑ o : Order 1, if (o.val.1.val + o.val.2.val + 1) % 2 = 1 % 2 then
      f o.val.1.val o.val.2.val else 0) = f 0 0 := by
  have hu : (Finset.univ : Finset (Order 1)) = {⟨(0,0),by decide⟩} := by decide
  rw [hu,Finset.sum_singleton]
  rfl

theorem order_two (f : ℕ → ℕ → ℝ) :
    (∑ o : Order 2, if (o.val.1.val + o.val.2.val + 1) % 2 = 2 % 2 then
      f o.val.1.val o.val.2.val else 0) = f 1 0 + f 0 1 := by
  have hu : (Finset.univ : Finset (Order 2)) =
      {⟨(0,0),by decide⟩,⟨(1,0),by decide⟩,⟨(0,1),by decide⟩} := by decide
  rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  change (0:ℝ) + (f 1 0 + f 0 1) = _
  rw [zero_add]

variable {p M : ℕ} (e : Fin 6) {F : Wave 4} {x : P 4}

theorem parity_sum (hp : p = 1 ∨ p = 2) (hF : F ∈ Lifts (M+1) x) (s : Pattern 4) :
    (∑ o : Order p, if (o.val.1.val + o.val.2.val + 1) % 2 = p % 2 then
      jetEnergy e s F o.val.1.val o.val.2.val else 0) = sumRows p M e s F := by
  have hh := hol_energy p e s hp hF
  rcases hp with rfl | rfl
  · rw [order_one]
    change jetEnergy e s F (1-1) 0 = _
    rw [hh]
    simp [sumRows,Fin.sum_univ_succ,rowWeight,add_assoc]
  rw [order_two,bar_energy 2 e s hF]
  change jetEnergy e s F (2-1) 0 + _ = _
  rw [hh]
  simp [sumRows,Fin.sum_univ_succ,rowWeight,add_assoc]

theorem pair_cost (hp : p = 1 ∨ p = 2) (hF : F ∈ Lifts (M+1) x) :
    pair p e F = cost p M e F := by
  rw [cost_sum,rows_count,← mul_assoc,show planeWeight p / 8 * 4 = planeWeight p / 2 by ring]
  unfold pair contact
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : s (ends e).1 = false
  · by_cases hj : s (ends e).2 = false
    · simp only [hi,hj,true_and,if_true]
      exact parity_sum e hp hF s
    · simp [hj]
  · simp [hi]

end
end FQHEResearch.StaticD05.Four
