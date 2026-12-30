import FQHEResearch.LaughlinE02Transposed

/-! Congruence between the Hankel Gram matrix and the signed Schur
minor of (13). Both changes of basis are evaluated explicitly. -/

open Matrix
open scoped Classical
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A B : ℕ} {d : ℤ}

theorem transition_star (a A : ℕ) (d : ℤ) :
    (transition a A d)ᴴ = (transition a A d)ᵀ := by
  ext i j
  exact transition_real _ _

theorem gram_congruence (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (d : ℤ) :
    gram e A d = (mult a * mult b) • (transition a A d * schurMinor e hA hB d *
      (transition a A d)ᴴ) := by
  let ε := parity (Fin.revPerm (n := N))
  have he : ε * mult a * (mult b * ε) = mult a * mult b := by
    calc
      _ = mult a * mult b * ε^2 := by ring
      _ = _ := by rw [show ε^2 = 1 from parity_sq _, mul_one]
  rw [gram_factor e hA hB (show B ≤ flux 2 N + 1 by omega),
    ← schur_reconstruct e hc]
  have ht : northMatrix a A d *
      (schurWindow a A d * coordinates e A B d * (schurWindow b B d)ᵀ) *
        southMatrix N a A b B d =
      (northMatrix a A d * schurWindow a A d) *
        (coordinates e A B d * ((schurWindow b B d)ᵀ * southMatrix N a A b B d)) := by
    simp only [Matrix.mul_assoc]
  unfold ε at he
  rw [ht, north_transition, selected_columns e hA hB, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, he, Matrix.mul_assoc, transition_star]

theorem transition_unit (a A : ℕ) (d : ℤ) : IsUnit (transition a A d) :=
  mulVec_injective_iff_isUnit.mp (transition_injective a A d)

def schurFeatures (e : Layout N a b) (A : ℕ) (d : ℤ) :=
  (transition a A d)⁻¹ * features e A d

theorem schur_scaled (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (d : ℤ) :
    (mult a * mult b) • schurMinor e hA hB d =
      schurFeatures e A d * (schurFeatures e A d)ᴴ := by
  have he := nonsing_inv_mul (transition a A d)
    ((isUnit_iff_isUnit_det _).mp (transition_unit a A d))
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_one] at ht
  rw [schurFeatures, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (features e A d), ← gram, gram_congruence e hA hB hc,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, Matrix.one_mul, Matrix.mul_assoc, ht, Matrix.mul_one]

end FQHEResearch.Laughlin.Boson
