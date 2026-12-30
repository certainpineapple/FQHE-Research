import FQHEResearch.JainA07Sector

/-! The loss in energy is the sum of squared norms of omitted
projector components. It is nonzero already on the four-body term. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA02PhysicalH0 JainA06

noncomputable def energy (T : fermions →ₗ[ℂ] fermions) (x : fermions) : ℝ :=
  (@inner ℂ _ _ x (T x)).re

noncomputable def omitted (S : Subset4) : fermions →ₗ[ℂ] State :=
  (allPart S - redPart S).comp fermions.subtype

theorem omitted_witness : omitted Finset.univ witness ≠ 0 := by
  have h : onSubset orderThree Finset.univ (physicalEquiv _ _ exampleFour) = 0 := by
    rw [onSubset,dif_neg (by simp),LinearMap.zero_apply]
  change allPart Finset.univ (physicalEquiv _ _ exampleFour) -
    redPart Finset.univ (physicalEquiv _ _ exampleFour) ≠ 0
  have hc : (Finset.univ : Subset4).card = 4 := by simp
  rw [redPart,LinearMap.add_apply,h,example_selected,add_zero,sub_zero,allPart,
    if_pos (by omega),hc,show cutoff 2 4 = 12 by decide,example_full]
  exact example_ne

theorem all_energy (x : fermions) :
    energy (compress allH) x = ∑ S, ‖allPart S x.val‖^2 := by
  rw [energy,compress_inner,allH_sum,inner_sum,Complex.re_sum]
  simp only [allPart_square]

theorem red_energy (x : fermions) :
    energy (compress redH) x = ∑ S, (@inner ℂ _ _ x.val (redPart S x.val)).re := by
  rw [energy,compress_inner,redH_sum,inner_sum,Complex.re_sum]

theorem all_nonneg (x : fermions) : 0 ≤ energy (compress allH) x := by
  rw [all_energy]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem red_nonneg (x : fermions) : 0 ≤ energy (compress redH) x := by
  rw [red_energy]
  apply Finset.sum_nonneg
  intro S _
  rw [redPart,LinearMap.add_apply,inner_add_right,Complex.add_re,subset_positive,subset_positive]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem energy_gap (x : fermions) :
    energy (compress allH) x - energy (compress redH) x = ∑ S, ‖omitted S x‖^2 := by
  rw [all_energy,red_energy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [← allPart_square,comparison,add_sub_cancel_right]
  rfl

end FQHEResearch.JainA07