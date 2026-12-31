import FQHEResearch.StaticD05PairCenterChart
import FQHEResearch.StaticD04SlotDerivative

/-! The physical relative derivative becomes exactly sqrt(2) times
the single relative-slot annihilator in the orthonormal chart. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

private theorem lower_pair_unit (k : Fin s) (f : P s) :
    lower (pairUnit k) f = pderiv k f := by
  simp [lower_apply,pairUnit,apply_ite,ite_mul]

private theorem lower_axis_scale (c : ℝ) (v : Axis s) (f : P s) :
    lower (c • v) f = C (c:ℂ) * lower v f := by
  simp only [lower_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,map_mul,
    Finset.mul_sum,mul_assoc]

private theorem lower_axis_add (v w : Axis s) (f : P s) :
    lower (v+w) f = lower v f + lower w f := by
  simp only [lower_apply,Pi.add_apply,Complex.ofReal_add,map_add,add_mul,Finset.sum_add_distrib]

private theorem lower_axis_sub (v w : Axis s) (f : P s) :
    lower (v-w) f = lower v f - lower w f := by
  simp only [lower_apply,Pi.sub_apply,Complex.ofReal_sub,map_sub,sub_mul,Finset.sum_sub_distrib]

private theorem pair_row_lower_i {i j : Fin s} (hne : i ≠ j) (f : P s) :
    lower (pairFrame i j i) f =
      C (pairRoot:ℂ)*pderiv i f-C (pairRoot:ℂ)*pderiv j f := by
  rw [show pairFrame i j i = pairRoot • (pairUnit i - pairUnit j) by simp [pairFrame],
    lower_axis_scale,lower_axis_sub,lower_pair_unit,lower_pair_unit,mul_sub]

private theorem pair_row_lower_j {i j : Fin s} (hne : i ≠ j) (f : P s) :
    lower (pairFrame i j j) f =
      C (pairRoot:ℂ)*pderiv i f+C (pairRoot:ℂ)*pderiv j f := by
  rw [show pairFrame i j j = pairRoot • (pairUnit i + pairUnit j) by simp [pairFrame,hne.symm],
    lower_axis_scale,lower_axis_add,lower_pair_unit,lower_pair_unit,mul_add]

theorem pair_chart_diff {i j : Fin s} (hne : i ≠ j) (f : P s) :
    pairChart i j (pairDiff i j f) =
      C ((2*pairRoot:ℝ):ℂ)*pderiv j (pairChart i j f) := by
  rw [pair_diff_apply,map_sub]
  change orthRotate (pairFrame i j) (pderiv j f) -
    orthRotate (pairFrame i j) (pderiv i f) = _
  rw [← lower_orthRotate (pairFrame i j) (pair_frame_orthonormal hne),
    ← lower_orthRotate (pairFrame i j) (pair_frame_orthonormal hne),
    pair_row_lower_j hne,pair_row_lower_i hne]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,map_mul,map_ofNat]
  change _ = (2 : P s)*C (pairRoot:ℂ)*pderiv j (orthRotate (pairFrame i j) f)
  ring

theorem pair_window_relative_derivative_bound {i j : Fin s} (hne : i ≠ j)
    (L : ℕ) (f : P s) :
    ‖pderiv j (pairChart i j (physicalPairWindow i j L f))‖^2 ≤
      (L:ℝ)*‖physicalPairWindow i j L f‖^2 := by
  rw [physical_pair_window_norm hne,physicalPairWindow,pair_chart_right_inverse hne]
  apply derivative_slot_bound
  intro m hm
  rw [slot_window_support,Finset.mem_filter] at hm
  exact hm.2

end
end FQHEResearch.StaticD05
