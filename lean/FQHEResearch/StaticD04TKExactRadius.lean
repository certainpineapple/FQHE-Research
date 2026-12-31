import FQHEResearch.StaticD03TKMatch
import FQHEResearch.StaticD07Radii

/-! Exact TK minimizer radii from the existing pinned 19×6
stationary integer lifts. All sums are checked by the kernel.
This supplies the sharp R²=4 in D.48 at the coordinate-block level. -/
namespace FQHEResearch.StaticD03.TK
open StaticD07 Block
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem single_metric_int :
    isum (fun i=>g i*(singleLift i)^2)=14634120096 := by decide +kernel

theorem joint_metric_int :
    isum (fun i=>isum (fun j=>g i*h j*(jointLift i j)^2))=
      951272081221547327155043449248 := by decide +kernel

theorem single_metric_ratio :
    mass northMass yA / 2 = (16937639:ℝ)/10546875 := by
  have H := congrArg (Int.cast (R:=ℝ)) single_metric_int
  simp only [cast_isum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at H
  unfold mass northMass yA
  simp only [div_pow,← mul_div_assoc,← Finset.sum_div,H]
  norm_num

theorem joint_metric_ratio :
    (∑ i,∑ j,northMass i*southMass j*(yAB i j)^2)/2 =
      (122334372585075530755535423:ℝ)/60472737330871119585583563 := by
  have H := congrArg (Int.cast (R:=ℝ)) joint_metric_int
  simp only [cast_isum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at H
  unfold northMass southMass yAB
  simp only [div_pow,← mul_div_assoc,← Finset.sum_div,H]
  norm_num

theorem tk_yA_fixed : yA ∈ fixed {0} basis := by
  rintro i (rfl : i=0)
  norm_num [basis,yA,single_low]

theorem tk_yAB_fixed : yAB ∈ both {0} {0} basis basis := by
  rintro i (rfl : i=0) j (rfl : j=0)
  norm_num [basis,yAB,joint_low]

theorem tk_yA_attains :
    minimum trimer (fixed {0} basis)=trimer yA := by
  have hY : yA 0=1 := by norm_num [yA,single_low]
  have he : minimum (quad north) (fixed {0} basis)=quad north yA := by
    rw [north_minimum,quad,dot_north,hY,one_mul]
  apply minimum_eq tk_yA_fixed
  intro z hz
  rw [trimer_eq,trimer_eq,← he]
  exact div_le_div_of_nonneg_right (minimum_le (fun _ _=>north_form.nonneg _) hz) (by norm_num)

theorem tk_yAB_attains :
    minimum (joint trimer dimer northMass southMass) (both {0} {0} basis basis)=
      joint trimer dimer northMass southMass yAB := by
  have hY : yAB 0 0=1 := by norm_num [yAB,joint_low]
  have he : minimum combined (both {0} {0} basis basis)=combined yAB := by
    rw [joint_minimum]
    have H := dot_joint yAB
    rw [joint_dot,hY,one_mul] at H
    exact H.symm
  apply minimum_eq tk_yAB_fixed
  intro z hz
  rw [joint_eq,joint_eq,← he]
  exact div_le_div_of_nonneg_right (minimum_le (fun _ _=>combined_form.nonneg _) hz) (by norm_num)

theorem tk_coordinate_radius :
    Radii A.localBlock B.localBlock 4 := by
  refine ⟨by norm_num,⟨yA,?_,?_,?_⟩,⟨yAB,?_,?_,?_⟩⟩
  · rw [matching.north_low,matching.north_input]
    exact tk_yA_fixed
  · rw [matching.north_low,matching.north_input,matching.north_contact]
    exact tk_yA_attains
  · unfold ratioA Block.normSq
    rw [matching.north_metric,matching.north_input,mass_north,single_metric_ratio]
    norm_num
  · unfold Block.allowed
    rw [matching.north_low,matching.south_low,matching.north_input,matching.south_input]
    exact tk_yAB_fixed
  · unfold Block.allowed Block.internal
    rw [matching.north_low,matching.south_low,matching.north_input,matching.south_input,
      matching.north_contact,matching.south_contact,matching.north_metric,matching.south_metric]
    exact tk_yAB_attains
  · unfold ratioAB Block.normSq
    rw [matching.north_metric,matching.south_metric,matching.north_input,matching.south_input,
      mass_north,mass_south,mul_one,joint_metric_ratio]
    norm_num

end
end FQHEResearch.StaticD03.TK
