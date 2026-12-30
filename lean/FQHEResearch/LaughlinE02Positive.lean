import FQHEResearch.LaughlinE02Congruence

/-! A normalized Gram factor for the transposed Schur minor. -/

open Matrix
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A B : ℕ} {d : ℤ}

def normalization (a b : ℕ) : ℂ :=
  (Real.sqrt ((Fintype.card (Equiv.Perm (Fin a)) : ℝ) * Fintype.card (Equiv.Perm (Fin b))) : ℂ)

theorem normalization_sq (a b : ℕ) :
    normalization a b * star (normalization a b) = mult a * mult b := by
  rw [normalization, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  simp [mult]

theorem normalization_ne (a b : ℕ) : normalization a b ≠ 0 := by
  have h := mul_ne_zero (mult_ne a) (mult_ne b)
  rw [← normalization_sq] at h
  exact left_ne_zero_of_mul h

def gramFactor (e : Layout N a b) (A : ℕ) (d : ℤ) :=
  (normalization a b)⁻¹ • schurFeatures e A d

theorem schur_gram (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (d : ℤ) :
    schurMinor e hA hB d = gramFactor e A d * (gramFactor e A d)ᴴ := by
  rw [gramFactor, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← schur_scaled e hA hB hc,
    smul_smul, smul_smul, star_inv₀, ← mul_inv, normalization_sq,
    inv_mul_cancel₀ (mul_ne_zero (mult_ne _) (mult_ne _)), one_smul]

theorem gramFactor_injective (e : Layout N a b) (hA : A ≤ N-1)
    (c : Label a A d → ℂ) (hc : c ≠ 0) : (gramFactor e A d)ᴴ *ᵥ c ≠ 0 := by
  have he := nonsing_inv_mul (transition a A d)
    ((isUnit_iff_isUnit_det _).mp (transition_unit a A d))
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_one] at ht
  rw [gramFactor, conjTranspose_smul, smul_mulVec_assoc, schurFeatures, conjTranspose_mul,
    ← mulVec_mulVec]
  apply smul_ne_zero (star_ne_zero.mpr (inv_ne_zero (normalization_ne _ _)))
  apply features_injective e hA
  intro h
  apply hc
  calc
    c = (transition a A d)ᴴ *ᵥ ((transition a A d)⁻¹ᴴ *ᵥ c) := by
      rw [mulVec_mulVec, ht, one_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

/-- Equation (13). After removal of the common sign, every nonzero
linear combination has strictly positive squared norm. -/
theorem schur_positive (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (c : Label a A d → ℂ) (hne : c ≠ 0) :
    0 < dotProduct (star c) (schurMinor e hA hB d *ᵥ c) := by
  let w := (gramFactor e A d)ᴴ *ᵥ c
  have he : star w = star c ᵥ* gramFactor e A d := by
    unfold w
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [schur_gram e hA hB hc, ← mulVec_mulVec, dotProduct_mulVec, ← he]
  exact lt_of_le_of_ne (dotProduct_star_self_nonneg w)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp (gramFactor_injective e hA c hne)))

end FQHEResearch.Laughlin.Boson
