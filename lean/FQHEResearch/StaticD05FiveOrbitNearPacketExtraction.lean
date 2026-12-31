import FQHEResearch.StaticD04CrossOccupiedProjectionNorm
import FQHEResearch.StaticD05NormalizedOccupiedWaveExtraction
import FQHEResearch.StaticD05FiveFixedDoubleBoost
import FQHEResearch.StaticD05FivePacketGram

/-! Actual extraction of one normalized packet from the true signed
ten-packet orbit. Error at most nine times the existing exact
exponential overlap envelope, before overall orbit normalization. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section

theorem five_packet_project_self {A : Finset (Fin 5)} (hA : A.card=3) (l n : ℕ) :
    axisOccupiedProject (fiveAxis A) n (fiveSignedPacket A l n)=fiveSignedPacket A l n := by
  rw [five_signed_packet_factor]
  unfold normalizedAxisPower
  let c : ℂ := ((Real.sqrt (n.factorial:ℝ))⁻¹:ℝ)
  have he : (C c*linear (fiveAxis A)^n)*fiveLocalInput A l=
      linear (fiveAxis A)^n*(C c*fiveLocalInput A l) := by ring
  change axisOccupiedProject (fiveAxis A) n ((C c*linear (fiveAxis A)^n)*fiveLocalInput A l)=_
  rw [he]
  apply axisOccupiedProject_of_occupied (fiveAxis A) (five_axis_unit hA)
  rw [C_mul',map_smul,five_local_input_vacuum,smul_zero]

theorem five_packet_cross_projection {A B : Finset (Fin 5)}
    (hA : A.card=3) (hB : B.card=3) (hne : A≠B)
    {l n : ℕ} (hn : 4*l≤n) :
    ‖axisOccupiedProject (fiveAxis A) n (fiveSignedPacket B l n)‖≤eta (2/3:ℝ) (4*l) n := by
  have h := axisOccupiedProject_cross_norm (five_axis_unit hA) (five_axis_unit hB)
    (by norm_num : (0:ℝ)≤2/3) (five_axis_overlap hA hB hne)
    (show n+4*l-n≤4*l by omega) hn
    (five_signed_packet_relative hB l n).grade (five_packet_project_self hB l n)
  simpa only [five_signed_packet_norm hB,mul_one] using h

theorem five_orbit_projection_error {A : Finset (Fin 5)} (hA : A∈fivePartitions)
    {l n : ℕ} (hn : 4*l≤n) :
    ‖axisOccupiedProject (fiveAxis A) n (fivePacketOrbit l n)-fiveSignedPacket A l n‖≤
      9*eta (2/3:ℝ) (4*l) n := by
  classical
  have hAc : A.card=3 := (Finset.mem_filter.mp hA).2
  let L := axisOccupiedProjectLinear (fiveAxis A) n
  have he : axisOccupiedProject (fiveAxis A) n (fivePacketOrbit l n)-fiveSignedPacket A l n =
      ∑ B ∈ fivePartitions.erase A,axisOccupiedProject (fiveAxis A) n (fiveSignedPacket B l n) := by
    change L (∑ B ∈ fivePartitions,fiveSignedPacket B l n)-fiveSignedPacket A l n=
      ∑ B ∈ fivePartitions.erase A,L (fiveSignedPacket B l n)
    rw [map_sum,← Finset.add_sum_erase fivePartitions (fun B=>L (fiveSignedPacket B l n)) hA]
    change axisOccupiedProject (fiveAxis A) n (fiveSignedPacket A l n)+_ -_ =_
    rw [five_packet_project_self hAc]
    abel
  rw [he]
  calc
    _ ≤ ∑ B ∈ fivePartitions.erase A,‖axisOccupiedProject (fiveAxis A) n
        (fiveSignedPacket B l n)‖ := norm_sum_le _ _
    _ ≤ ∑ _B ∈ fivePartitions.erase A,eta (2/3:ℝ) (4*l) n := by
      refine Finset.sum_le_sum fun B hB=>?_
      have he := Finset.mem_erase.mp hB
      exact five_packet_cross_projection hAc (Finset.mem_filter.mp he.2).2 he.1.symm hn
    _ = _ := by rw [Finset.sum_const,Finset.card_erase_of_mem hA,five_partition_card] <;> norm_num

theorem five_orbit_normalized_tail_error {A : Finset (Fin 5)} (hA : A∈fivePartitions)
    {l n : ℕ} (hn : 4*l≤n) :
    ‖normalizedOccupiedTail (fiveAxis A) n (fivePacketOrbit l n)-fiveLocalInput A l‖≤
      9*eta (2/3:ℝ) (4*l) n := by
  have hu := five_axis_unit (Finset.mem_filter.mp hA).2
  have hv : lower (fiveAxis A)
      (normalizedOccupiedTail (fiveAxis A) n (fivePacketOrbit l n)-fiveLocalInput A l)=0 := by
    rw [map_sub,normalized_occupied_tail_vacuum _ hu,five_local_input_vacuum,sub_zero]
  have H := normalized_axis_vacuum_norm_sq hu hv n
  rw [mul_sub,normalized_occupied_tail_factor,← five_signed_packet_factor] at H
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H
  rw [← he]
  exact five_orbit_projection_error hA hn

end
end FQHEResearch.StaticD05
