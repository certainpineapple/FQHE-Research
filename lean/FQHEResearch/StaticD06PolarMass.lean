import FQHEResearch.StaticD06LiftJet
import FQHEResearch.StaticD06PolarJets
import FQHEResearch.StaticD06JetChannels
import FQHEResearch.StaticD06Carry

/-! Gaussian integration of the Taylor jets on each spectator pattern.
Use the calibrated isometry for the pair center and the orthogonality
of its three possible cyclotron occupations. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MeasureTheory StaticD01
noncomputable section

variable {M a : ℕ} {x : P 4} {F : Wave 4} {e : Edge} {c : Spin}

theorem scalar_channel (hf : F ∈ Lifts M x) {q : ℕ} (hq : q ≤ M+2)
    {f : P 4} {i : Channel} (h : center e f = (2:ℂ)^a • outputRow e q c i F) :
    scalar (Four.chart e f) (Four.chart e f) =
      ((4^a * channelMass M e c F q i : ℝ) : ℂ) := by
  have hr : Relative 4 (outgoing M q c) (center e f) := by
    rw [h,← MvPolynomial.C_mul']
    exact (output_grade hq hq e c i hf).1.scale _
  rw [chart_norm hr,h,map_smul,norm_smul,mul_pow,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,
    ← pow_mul,mul_comm a, pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_div_assoc]
  rfl

variable (e : Edge) (c : Spin)

theorem integral_hol (hf : F ∈ Lifts M x) (ha : a ≤ M) :
    Four.jetEnergy e (seat e c) F a 0 =
      4^a * channelMass M e c F (a+2) 0 +
      1/2 * (4^a * channelMass M e c F (a+1) 3) +
      1/2 * (4^a * channelMass M e c F a 2) := by
  unfold Four.jetEnergy
  simp_rw [packet_hol]
  apply Complex.ofReal_injective
  rw [bracket_sq,centerPacket_inner,scalar_channel hf (by omega) (lift_ground e c F a),
    scalar_channel hf (by omega) (lift_plus e c F a),scalar_channel hf (by omega) (lift_two e c F a)]
  push_cast
  rfl

theorem integral_bar (hf : F ∈ Lifts M x) (ha : a ≤ M) :
    Four.jetEnergy e (seat e c) F a 1 = 4^a * channelMass M e c F (a+1) 1 := by
  unfold Four.jetEnergy
  simp_rw [packet_bar]
  change (∫ u, ‖value (Four.chart e (taylor e a (anti e (seat e c) F))) u‖^2 ∂sphere 4) = _
  apply Complex.ofReal_injective
  rw [bracket_sq]
  exact scalar_channel hf (by omega) (lift_anti e c F a)

theorem integral_double (hf : F ∈ Lifts M x) (ha : a ≤ M) :
    Four.jetEnergy e (seat e c) F a 2 = 4^a * channelMass M e c F a 2 := by
  unfold Four.jetEnergy
  simp_rw [packet_double,norm_neg]
  change (∫ u, ‖value (Four.chart e (taylor e a (twoBars e (seat e c) F))) u‖^2 ∂sphere 4) = _
  apply Complex.ofReal_injective
  rw [bracket_sq]
  exact scalar_channel hf (by omega) (lift_two e c F a)

theorem integral_high (F : Wave 4) (a b : ℕ) :
    Four.jetEnergy e (seat e c) F a (b+3) = 0 := by
  simp [Four.jetEnergy,packet_high]

end
end FQHEResearch.StaticD06
