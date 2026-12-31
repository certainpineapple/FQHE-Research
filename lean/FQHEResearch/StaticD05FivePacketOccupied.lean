import FQHEResearch.StaticD05FivePacketVacuum
import FQHEResearch.StaticD04Leibniz
import FQHEResearch.StaticD05GaussianFive

/-! Exact occupation norm of an individual labelled packet.
This does not assert full five-particle exchange symmetry; that
requires the subsequent signed sum over the ten partitions. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def fiveOccupied (A : Finset (Fin 5)) (l n : ℕ) : P 5 :=
  linear (fiveAxis A)^n * fivePacketBase A l

private theorem five_linear_power_relative {A : Finset (Fin 5)} (hA : A.card = 3)
    (n : ℕ) : Relative 5 n (linear (fiveAxis A)^n) := by
  induction n with
  | zero => simpa using (Relative.const (n := 5) 1)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (five_axis_linear_relative hA)

theorem five_occupied_relative {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    Relative 5 (n+4*l) (fiveOccupied A l n) :=
  (five_linear_power_relative hA n).mul (five_packet_base_relative hA l)

theorem five_occupied_norm_sq {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    ‖fiveOccupied A l n‖^2 = n.factorial * ‖fivePacketBase A l‖^2 :=
  occupied_norm (five_axis_unit hA) n (five_packet_base_vacuum A l)

theorem five_occupied_norm {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    ‖fiveOccupied A l n‖ = Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase A l‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [five_occupied_norm_sq hA,mul_pow,Real.sq_sqrt (by positivity)]

theorem five_occupied_scale_pos (A : Finset (Fin 5)) (l n : ℕ) :
    0 < Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase A l‖ := by
  exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n))
    (norm_pos_iff.mpr (five_packet_base_nonzero A l))

def fivePacket (A : Finset (Fin 5)) (l n : ℕ) : P 5 :=
  C (((Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase A l‖)⁻¹ : ℝ) : ℂ) *
    fiveOccupied A l n

theorem five_packet_relative {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    Relative 5 (n+4*l) (fivePacket A l n) :=
  (five_occupied_relative hA l n).scale _

theorem five_packet_norm {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    ‖fivePacket A l n‖ = 1 := by
  have hp := five_occupied_scale_pos A l n
  unfold fivePacket
  rw [C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le),five_occupied_norm hA]
  exact inv_mul_cancel₀ hp.ne'

theorem five_packet_gaussian_size {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    Sector.size (fivePacket A l n) = 1 := by
  rw [Sector.gaussian_norm,five_packet_norm hA,one_pow]

end
end FQHEResearch.StaticD05
