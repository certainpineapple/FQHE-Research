import FQHEResearch.StaticD06Gram

/-! The two opposite spectator traces are the two parts of (D.43). -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

def parts (x : C9) : ProductAmplitude × ProductAmplitude :=
  (fun i => reVec (x i),fun i => imVec (x i))

theorem parts_cost (p j k : ℕ) (x : C9) :
    side p j k x + side p k j (transpose x) =
      extend (jointEnergy p j k) (parts x) := by
  simp only [side,jetComplex,transpose,extend,parts,jointEnergy,joint,reVec,imVec,
    mul_add,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  rfl

theorem sides_bound (p j k : ℕ) (x : C9) :
    productMinimum p j k (x 0 0) ≤ side p j k x + side p k j (transpose x) := by
  rw [parts_cost]
  rw [productMinimum]
  refine minimum_le ?_ (show parts x ∈ fiber (fun y : ProductAmplitude => y 0 0) (x 0 0)
    from ⟨rfl,rfl⟩)
  intro y _
  rw [extend,joint_ordered,joint_ordered,← mul_add]
  exact mul_nonneg (div_nonneg (scale_pos p).le (mul_pos (fact_pos j) (fact_pos k)).le)
    (add_nonneg ((ordered_form p j k).nonneg _) ((ordered_form p j k).nonneg _))

theorem sides_min (p j k : ℕ) (z : ℂ) :
    ∃ x : C9, x 0 0 = z ∧ side p j k x + side p k j (transpose x) =
      productMinimum p j k z := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he,_⟩ := complex_lift (read := fun y : ProductAmplitude => y 0 0)
    (ordered_form p j k) (fun _ _ => rfl) (ordered_attained p j k) z
  let x : C9 := fun i l => ⟨a i l,b i l⟩
  refine ⟨x,Complex.ext ha hb,?_⟩
  rw [parts_cost,productMinimum_eq,twoLow,← he,extend,joint_ordered,joint_ordered,← mul_add]
  rfl

theorem productMinimum_swap (p j k : ℕ) (z : ℂ) :
    productMinimum p k j z = productMinimum p j k z := by
  rw [productMinimum_eq,productMinimum_eq,ordered_swap,mul_comm (k.factorial:ℝ)]

end
end FQHEResearch.StaticD06
