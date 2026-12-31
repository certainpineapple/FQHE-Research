import FQHEResearch.StaticD05InternalCenterVacuum
import FQHEResearch.StaticD05FiveLiftOrbit

/-! Internal-edge rows of a fixed separation-vacuum lift remain
vacuum in the rotated separation direction. The large power
factors out with precisely its original factorial normalization. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

private theorem axis_linear_pderiv (v : Axis s) (i : Fin s) :
    pderiv i (linear v) = C (v i:ℂ) := by
  simp [linear,pderiv_C_mul,pderiv_X,Pi.single_apply]

theorem normalized_axis_pair_diff_zero {i j : Fin s} {v : Axis s}
    (hv : v i=v j) (n : ℕ) : pairDiff i j (normalizedAxisPower v n) = 0 := by
  unfold normalizedAxisPower
  simp only [pair_diff_apply,pderiv_C_mul,pderiv_pow,axis_linear_pderiv,hv,sub_self]

private theorem zero_slot_linear_transverse {j : Fin s} {v : Axis s} (hv : v j=0) :
    zeroSlot j (linear v) = linear v := by
  unfold linear
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k=j
  · subst k; simp [hv]
  · simp [h]

theorem internal_center_axis_power {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hv : v i=v j) (n : ℕ) :
    pairCenterRead i j (normalizedAxisPower v n) =
      normalizedAxisPower (pairAxisImage i j v) n := by
  have hz : pairAxisImage i j v j=0 := by
    rw [pair_axis_image_rel hne,hv,sub_self,mul_zero]
  unfold pairCenterRead normalizedAxisPower
  rw [map_mul,map_mul,map_pow,map_pow,pair_chart_linear,zero_slot_linear_transverse hz]
  have hc : ∀ c : ℂ, pairChart i j (C c)=C c := orthRotate_C _
  rw [hc,zero_slot_C]

theorem actual_internal_row_factor {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hv : v i=v j) (p n : ℕ) (G : Wave s) (b : Pattern s) (r : Fin 4) :
    actualPairRow p i j (factorWave (normalizedAxisPower v n) G) b r =
      normalizedAxisPower (pairAxisImage i j v) n * actualPairRow p i j G b r := by
  rw [actual_pair_row_factor p (normalized_axis_pair_diff_zero hv n),
    internal_center_axis_power hne hv]

theorem actual_internal_row_vacuum {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hv : v i=v j) (p : ℕ) (G : Wave s) (hG : ∀ b, lower v (G b)=0)
    (b : Pattern s) (r : Fin 4) :
    lower (pairAxisImage i j v) (actualPairRow p i j G b r) = 0 := by
  have hm : lower v (pairMix i j G b)=0 := by simp [pairMix,hG]
  have hp : lower v (pairPlus i j G b)=0 := by simp [pairPlus,hG]
  have hd : lower v (pairDouble i j G b)=0 := hG _
  have ha : lower v (pairAnti i j G b)=0 := by
    simp [pairAnti,lower_pair_diff_commute,hm,hd]
  have hg : lower v (pairGround i j G b)=0 := by
    simp only [pairGround,C_mul',map_sub,map_smul,lower_pair_diff_commute,
      hG,hm,hd,map_zero,smul_zero,sub_zero]
  have hderive (f : P s) (hf : lower v f=0) : lower v (pairJetDerive p i j f)=0 := by
    rw [lower_pair_derive_commute,hf]
    simp [pairJetDerive]
  have hcenter : pairCenterRead i j (0 : P s)=0 := by simp [pairCenterRead]
  fin_cases r <;> simp [actualPairRow,lower_internal_center_read hne hv,
    hderive _ hg,hderive _ hp,hderive _ hd,ha,hcenter]

end
end FQHEResearch.StaticD05
