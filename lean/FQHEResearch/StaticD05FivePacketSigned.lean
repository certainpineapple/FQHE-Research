import FQHEResearch.StaticD05FivePacketRelabel

/-! Shuffle-signed normalized packet and its exact exchange character. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def fiveSignedBase (A : Finset (Fin 5)) (l : ℕ) : P 5 :=
  C (fiveShuffle A ^ l) * fivePacketBase A l

theorem five_signed_base_factor (A : Finset (Fin 5)) (l : ℕ) :
    fiveSignedBase A l * fiveCross A ^ l = (chargedVandermonde : P 5)^l := by
  have hb : fivePacketBase A 1 ^ l = fivePacketBase A l := by
    simp [fivePacketBase,← Finset.prod_pow]
  have h := congrArg (fun z : P 5 => z^l) (five_base_cross_factor A)
  simp only [mul_pow,← map_pow,hb] at h
  exact h

theorem five_signed_base_swap (A : Finset (Fin 5)) (l : ℕ)
    {i j : Fin 5} (hne : i ≠ j) :
    rename (Equiv.swap i j) (fiveSignedBase A l) =
      (-1 : P 5)^l * fiveSignedBase (fiveRelabel (Equiv.swap i j) A) l := by
  let B := fiveRelabel (Equiv.swap i j) A
  letI : NoZeroDivisors (P 5) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 5
  have hD : rename (Equiv.swap i j) (chargedVandermonde : P 5) =
      (-1 : P 5)*chargedVandermonde := by
    rw [JainA05RowPermutation.charged_eq_Delta 4,
      JainA02PhysicalDelta.Delta_rename,Equiv.Perm.sign_swap hne] <;> norm_num
  have h := congrArg (rename (Equiv.swap i j)) (five_signed_base_factor A l)
  rw [map_mul,map_pow,five_cross_relabel,map_pow,hD,mul_pow] at h
  change rename (Equiv.swap i j) (fiveSignedBase A l) * fiveCross B^l =
    (-1 : P 5)^l * (chargedVandermonde : P 5)^l at h
  rw [← five_signed_base_factor B l,← mul_assoc] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (five_cross_nonzero B)) h

theorem five_shuffle_norm (A : Finset (Fin 5)) : ‖fiveShuffle A‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← norm_pow,five_shuffle_sq,norm_one,one_pow]

theorem five_signed_base_norm (A : Finset (Fin 5)) (l : ℕ) :
    ‖fiveSignedBase A l‖ = ‖fivePacketBase A l‖ := by
  rw [fiveSignedBase,C_mul',norm_smul,norm_pow,five_shuffle_norm,one_pow,one_mul]

theorem five_base_norm_swap (A : Finset (Fin 5)) (l : ℕ)
    {i j : Fin 5} (hne : i ≠ j) :
    ‖fivePacketBase A l‖ = ‖fivePacketBase (fiveRelabel (Equiv.swap i j) A) l‖ := by
  have h := congrArg norm (five_signed_base_swap A l hne)
  rw [five_fischer_norm_relabel,five_signed_base_norm] at h
  have hs (z : P 5) : ‖(-1 : P 5)^l * z‖ = ‖z‖ := by
    rw [show (-1 : P 5) = C (-1 : ℂ) by simp,← map_pow,C_mul',norm_smul]
    simp
  rw [hs,five_signed_base_norm] at h
  exact h

def fiveSignedPacket (A : Finset (Fin 5)) (l n : ℕ) : P 5 :=
  C (fiveShuffle A ^ l) * fivePacket A l n

theorem five_signed_packet_expand (A : Finset (Fin 5)) (l n : ℕ) :
    fiveSignedPacket A l n =
      C (((Real.sqrt (n.factorial : ℝ) * ‖fivePacketBase A l‖)⁻¹ : ℝ) : ℂ) *
        (linear (fiveAxis A)^n * fiveSignedBase A l) := by
  simp only [fiveSignedPacket,fivePacket,fiveOccupied,fiveSignedBase]
  ring

theorem five_signed_packet_swap (A : Finset (Fin 5)) (l n : ℕ)
    {i j : Fin 5} (hne : i ≠ j) :
    rename (Equiv.swap i j) (fiveSignedPacket A l n) =
      (-1 : P 5)^l * fiveSignedPacket (fiveRelabel (Equiv.swap i j) A) l n := by
  rw [five_signed_packet_expand,five_signed_packet_expand,map_mul,map_mul,
    rename_C,map_pow,five_linear_relabel,five_signed_base_swap _ _ hne,
    five_base_norm_swap _ _ hne]
  ring

theorem five_signed_packet_relative {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    Relative 5 (n+4*l) (fiveSignedPacket A l n) :=
  (five_packet_relative hA l n).scale _

theorem five_signed_packet_norm {A : Finset (Fin 5)} (hA : A.card = 3) (l n : ℕ) :
    ‖fiveSignedPacket A l n‖ = 1 := by
  rw [fiveSignedPacket,C_mul',norm_smul,norm_pow,five_shuffle_norm,one_pow,
    one_mul,five_packet_norm hA]

end
end FQHEResearch.StaticD05
