import FQHEResearch.StaticD05ActualPairRowFactor
import FQHEResearch.StaticD05FiveFixedCrossWindow

/-! Vacuum in the fixed separation direction is stable under the
actual relative derivative and the centre-chart readout on an
internal edge. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem lower_pderiv_commute (v : Axis s) (i : Fin s) (f : P s) :
    lower v (pderiv i f) = pderiv i (lower v f) := by
  simp only [lower_apply,map_sum,pderiv_C_mul,commute_deriv _ i]

theorem lower_pair_diff_commute (v : Axis s) (i j : Fin s) (f : P s) :
    lower v (pairDiff i j f) = pairDiff i j (lower v f) := by
  simp only [pair_diff_apply,map_sub,lower_pderiv_commute]

theorem lower_pair_derive_commute (v : Axis s) (p : ℕ) (i j : Fin s) (f : P s) :
    lower v (pairJetDerive p i j f) = pairJetDerive p i j (lower v f) := by
  unfold pairJetDerive
  split_ifs
  · rfl
  · exact lower_pair_diff_commute v i j f

theorem lower_rotated_axis (A : Fin s → Axis s)
    (hA : ∀ i j : Fin s, dot (A i) (A j) = if i=j then 1 else 0)
    (v : Axis s) (f : P s) :
    lower (fun r => ∑ k, v k*A k r) (orthRotate A f) =
      orthRotate A (lower v f) := by
  have he : lower (fun r => ∑ k, v k*A k r) (orthRotate A f) =
      ∑ k, C (v k:ℂ)*lower (A k) (orthRotate A f) := by
    simp only [lower_apply,Complex.ofReal_sum,Complex.ofReal_mul,map_sum,map_mul,
      Finset.sum_mul,Finset.mul_sum,mul_assoc,orthRotate_C]
    exact Finset.sum_comm
  rw [he]
  simp_rw [lower_orthRotate A hA]
  simp only [lower_apply,map_sum,map_mul,orthRotate_C]

theorem lower_zero_slot (v : Axis s) {j : Fin s} (hv : v j=0) (f : P s) :
    lower v (zeroSlot j f) = zeroSlot j (lower v f) := by
  simp only [lower_apply,map_sum,map_mul,zero_slot_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k=j
  · subst k; simp [hv]
  · rw [zero_slot_derivative_ne hk]

theorem lower_internal_center_read {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hv : v i=v j) (f : P s) :
    lower (pairAxisImage i j v) (pairCenterRead i j f) =
      pairCenterRead i j (lower v f) := by
  have hz : pairAxisImage i j v j=0 := by
    rw [pair_axis_image_rel hne,hv,sub_self,mul_zero]
  unfold pairCenterRead
  rw [lower_zero_slot _ hz]
  change zeroSlot j (lower (fun r => ∑ k,v k*pairFrame i j k r) (orthRotate (pairFrame i j) f)) =
    zeroSlot j (orthRotate (pairFrame i j) (lower v f))
  rw [lower_rotated_axis (pairFrame i j) (pair_frame_orthonormal hne)]

end
end FQHEResearch.StaticD05
