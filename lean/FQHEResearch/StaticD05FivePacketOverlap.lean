import FQHEResearch.StaticD05FivePacketSigned
import FQHEResearch.StaticD04Overlap

/-! Apply the existing high-occupation matrix element estimate to
the actual normalized, shuffle-signed packets. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial StaticD07
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

private theorem scaled_overlap {x y : P 5} {ε : ℝ}
    (h : ‖⟪x,y⟫_ℂ‖ ≤ ε * (‖x‖ * ‖y‖)) (a b : ℂ) :
    ‖⟪a • x,b • y⟫_ℂ‖ ≤ ε * (‖a • x‖ * ‖b • y‖) := by
  rw [inner_smul_left,inner_smul_right]
  simp only [norm_mul,starRingEnd_apply,norm_star,norm_smul]
  calc
    _ = (‖a‖*‖b‖)*‖⟪x,y⟫_ℂ‖ := by ring
    _ ≤ (‖a‖*‖b‖)*(ε*(‖x‖*‖y‖)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem five_occupied_overlap {A B : Finset (Fin 5)}
    (hA : A.card = 3) (hB : B.card = 3) (hne : A ≠ B)
    {l n : ℕ} (hn : 4*l ≤ n) :
    ‖⟪fiveOccupied A l n,fiveOccupied B l n⟫_ℂ‖ ≤
      eta (2/3 : ℝ) (4*l) n *
        (‖fiveOccupied A l n‖ * ‖fiveOccupied B l n‖) :=
  overlap (five_axis_unit hA) (five_axis_unit hB)
    (five_packet_base_relative hA l).grade (five_packet_base_relative hB l).grade
    (five_packet_base_vacuum A l) (five_packet_base_vacuum B l)
    (five_axis_overlap hA hB hne) le_rfl hn

set_option maxHeartbeats 1000000 in
theorem five_signed_packet_overlap {A B : Finset (Fin 5)}
    (hA : A.card = 3) (hB : B.card = 3) (hne : A ≠ B)
    {l n : ℕ} (hn : 4*l ≤ n) :
    ‖⟪fiveSignedPacket A l n,fiveSignedPacket B l n⟫_ℂ‖ ≤
      eta (2/3 : ℝ) (4*l) n := by
  have h : ‖⟪fiveSignedPacket A l n,fiveSignedPacket B l n⟫_ℂ‖ ≤
      eta (2/3 : ℝ) (4*l) n *
        (‖fiveSignedPacket A l n‖ * ‖fiveSignedPacket B l n‖) := by
    let a : ℂ := fiveShuffle A ^ l *
      (((Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase A l‖)⁻¹ : ℝ) : ℂ)
    let b : ℂ := fiveShuffle B ^ l *
      (((Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase B l‖)⁻¹ : ℝ) : ℂ)
    have ha : fiveSignedPacket A l n = a • fiveOccupied A l n := by
      simp only [fiveSignedPacket,fivePacket,← mul_assoc,← map_mul,C_mul',smul_smul,a]
    have hb : fiveSignedPacket B l n = b • fiveOccupied B l n := by
      simp only [fiveSignedPacket,fivePacket,← mul_assoc,← map_mul,C_mul',smul_smul,b]
    rw [ha,hb]
    exact scaled_overlap (x := fiveOccupied A l n) (y := fiveOccupied B l n)
      (ε := eta (2/3 : ℝ) (4*l) n) (five_occupied_overlap hA hB hne hn) a b
  simpa only [five_signed_packet_norm hA,five_signed_packet_norm hB,one_mul,mul_one] using h

end
end FQHEResearch.StaticD05
