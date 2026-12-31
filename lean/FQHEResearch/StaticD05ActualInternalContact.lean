import FQHEResearch.StaticD05ActualInternalRow

/-! Attaching a normalized separation power preserves the actual
internal-edge energy of a fixed separation-vacuum lift. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem normalized_axis_vacuum_norm_sq {v : Axis s} (hv : dot v v=1)
    {f : P s} (hf : lower v f=0) (n : ℕ) :
    ‖normalizedAxisPower v n*f‖^2 = ‖f‖^2 := by
  have hn : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [normalizedAxisPower,mul_assoc,C_mul',norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hn.le,occupied_norm hv n hf,
    ← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

theorem actual_internal_row_norm_sq {i j : Fin s} (hne : i ≠ j) {v : Axis s}
    (hunit : dot v v=1) (hv : v i=v j) (p n : ℕ) (G : Wave s)
    (hG : ∀ b, lower v (G b)=0) (b : Pattern s) (r : Fin 4) :
    ‖actualPairRow p i j (factorWave (normalizedAxisPower v n) G) b r‖^2 =
      ‖actualPairRow p i j G b r‖^2 := by
  rw [actual_internal_row_factor hne hv]
  apply normalized_axis_vacuum_norm_sq
  · exact (pair_axis_image_dot hne v).trans hunit
  · exact actual_internal_row_vacuum hne hv p G hG b r

theorem actual_internal_contact_constant {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) {v : Axis s} (hunit : dot v v=1) (hv : v i=v j)
    (n : ℕ) (G : Wave s) (hG : ∀ b, lower v (G b)=0) :
    contact i j p (factorWave (normalizedAxisPower v n) G) = contact i j p G := by
  rw [actual_contact_rows hp hne,actual_contact_rows hp hne]
  simp only [actualRowEnergy,actual_internal_row_norm_sq hne hunit hv p n G hG]

end
end FQHEResearch.StaticD05
