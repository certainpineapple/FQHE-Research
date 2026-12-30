import FQHEResearch.LaughlinE05WeightsPhysical

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 Finset
noncomputable section

def slaterCoordinate (flux : ℕ) (x : State a L) (e : Expo a) : ℝ :=
  normFactor flux e * x.val (orbitalTest L e)

theorem pairOp_physical (hf : L ≤ flux) (K : ℕ) (w : ℕ → ℝ) (x : State 2 L) :
    pairOp L K w x = ∑ j ∈ physIndex L K, w j * orbitalWeight flux (exTwo (K-j) j) *
      slaterCoordinate flux x (exTwo (K-j) j) := by
  rw [pairOp_eval]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ L ∧ K-j ≤ L := by
    simp only [physIndex,mem_filter,mem_range] at hj
    omega
  have he : Fits L (exTwo (K-j) j) := by
    intro i
    fin_cases i
    · simpa using hj'.2
    · simpa using hj'.1
  rw [physical_coordinate hf _ he]
  unfold slaterCoordinate
  ring

theorem tripleOp_physical (hf : L ≤ flux) (K : ℕ) (x : State 3 L) :
    tripleOp L K x = ∑ f : Ordered 3 (L+1),
      if (∑ i, tupleExp f.val i) = K then
        vandThree (tupleExp f.val) * orbitalWeight flux (tupleExp f.val) *
          slaterCoordinate flux x (tupleExp f.val) else 0 := by
  classical
  rw [tripleOp_ordered]
  unfold orderedTriple
  rw [LinearMap.sum_apply]
  apply sum_congr rfl
  intro f _
  by_cases h : (∑ i, tupleExp f.val i) = K
  · rw [if_pos h,if_pos h,LinearMap.smul_apply,test_apply,
      physical_coordinate hf _ (tupleExp_fits f.val)]
    unfold slaterCoordinate
    simp only [smul_eq_mul]
    ring
  · rw [if_neg h,if_neg h]
    rfl

end
end FQHEResearch.LaughlinE05
