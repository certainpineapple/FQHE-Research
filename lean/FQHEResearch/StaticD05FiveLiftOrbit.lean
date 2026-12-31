import FQHEResearch.StaticD05FiveFixedCrossContactDecay
import FQHEResearch.StaticD05FivePhysicalTrial
import FQHEResearch.StaticD05CommonLiftAssembly

/-! Explicit normalized fixed local input and the one common lift of
the signed orbit. No minimization or separate-per-edge lift is used. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def fiveLocalInput (A : Finset (Fin 5)) (l : ℕ) : P 5 :=
  C ((‖fivePacketBase A l‖⁻¹ : ℝ):ℂ)*fiveSignedBase A l

theorem five_local_input_relative {A : Finset (Fin 5)} (hA : A.card=3) (l : ℕ) :
    Relative 5 (4*l) (fiveLocalInput A l) :=
  ((five_packet_base_relative hA l).scale _).scale _

theorem five_local_input_norm (A : Finset (Fin 5)) (l : ℕ) :
    ‖fiveLocalInput A l‖ = 1 := by
  have hn : ‖fivePacketBase A l‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (five_packet_base_nonzero A l)
  rw [fiveLocalInput,C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),five_signed_base_norm,inv_mul_cancel₀ hn]

theorem normalized_five_axis_relative {A : Finset (Fin 5)} (hA : A.card=3) (n : ℕ) :
    Relative 5 n (normalizedAxisPower (fiveAxis A) n) := by
  have h (r : ℕ) : Relative 5 r (linear (fiveAxis A)^r) := by
    induction r with
    | zero => simpa using (Relative.const (n:=5) 1)
    | succ r ih => rw [pow_succ]; exact ih.mul (five_axis_linear_relative hA)
  exact (h n).scale _

theorem five_signed_packet_factor (A : Finset (Fin 5)) (l n : ℕ) :
    fiveSignedPacket A l n = normalizedAxisPower (fiveAxis A) n * fiveLocalInput A l := by
  rw [five_signed_packet_expand]
  unfold normalizedAxisPower fiveLocalInput
  rw [mul_inv_rev,Complex.ofReal_mul,map_mul]
  ring

def fiveLiftOrbit (l n : ℕ) (G : Finset (Fin 5) → Wave 5) : Wave 5 :=
  ∑ A ∈ fivePartitions, factorWave (normalizedAxisPower (fiveAxis A) n) (G A)

theorem five_lift_orbit_mem (l n : ℕ) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A ∈ Lifts (4*l) (fiveLocalInput A l)) :
    fiveLiftOrbit l n G ∈ Lifts (n+4*l) (fivePacketOrbit l n) := by
  unfold fiveLiftOrbit fivePacketOrbit
  refine sum_lifts_same_degree fivePartitions (fun A => fiveSignedPacket A l n)
    (fun A => factorWave (normalizedAxisPower (fiveAxis A) n) (G A)) ?_
  intro A hA
  change factorWave (normalizedAxisPower (fiveAxis A) n) (G A) ∈ Lifts (n+4*l) (fiveSignedPacket A l n)
  rw [five_signed_packet_factor]
  exact factorWave_lifts (normalized_five_axis_relative (Finset.mem_filter.mp hA).2 n) (hG A hA)

def fiveTrialLift (p n : ℕ) (G : Finset (Fin 5) → Wave 5) : Wave 5 :=
  factorWave (C ((‖fivePacketOrbit (p-1) n‖⁻¹ : ℝ):ℂ)) (fiveLiftOrbit (p-1) n G)

theorem five_trial_lift_mem (p n : ℕ) (G : Finset (Fin 5) → Wave 5)
    (hG : ∀ A ∈ fivePartitions, G A ∈ Lifts (4*(p-1)) (fiveLocalInput A (p-1))) :
    fiveTrialLift p n G ∈ Lifts (n+4*(p-1)) (fivePhysicalTrial p n) :=
  scalar_lifts _ (five_lift_orbit_mem (p-1) n G hG)

end
end FQHEResearch.StaticD05
