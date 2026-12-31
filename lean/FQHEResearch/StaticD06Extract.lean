import FQHEResearch.StaticD06EdgeAxes

/-! Extracting one power of a pair difference directly in four
variables. All other oscillators are untouched. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

def directed (e : Edge) (n j k : ℕ) :=
  ket (chart e) n (order e j k).1 (order e j k).2

theorem directed_mul (e : Edge) (n j k : ℕ) :
    line e ^ j * directed e n 0 k = directed e n j k := by
  rw [← edge_create,directed,directed]
  unfold order axisIndex ket
  split <;> simp <;> ring

theorem centered_ket (e : Edge) (n k : ℕ) :
    center e (directed e n 0 k) = directed e n 0 k := by
  have h₀ : (0:I) ≠ axisIndex e := by unfold axisIndex; split <;> decide
  have h₁ := centered_coord e (other_index e).symm
  have he : directed e n 0 k =
      coord (chart e) 0 ^ n * coord (chart e) (axisIndex (opposite e)) ^ k := by
    unfold directed ket order axisIndex opposite
    dsimp only
    split_ifs <;> first | omega | simp
  rw [he,map_mul,map_pow,map_pow,centered_coord e h₀,h₁]

theorem pairing_center (e : Edge) (d : ℕ) (f g : P 4) :
    pairing d f (center e g) = pairing d (center e f) g := by
  unfold pairing center
  rw [tensor_adjoint _ _ (average_symm e)]

theorem pairing_diff (e : Edge) (d r : ℕ) (f g : P 4) :
    pairing d f ((diff e ^ r) g) = pairing (d+r) (line e ^ r * f) g := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Module.End.mul_apply,ih,pow_succ',mul_assoc,← Nat.add_assoc,
      ← edge_create,coord,pairing_create,edge_lower]

def extract (e : Edge) (j : ℕ) : P 4 →ₗ[ℂ] P 4 :=
  ((oscillatorWeight 1 j : ℂ)⁻¹) • (mid e ∘ₗ (diff e ^ j))

theorem extract_eq (e : Edge) (j : ℕ) (g : P 4) :
    extract e j g = C ((oscillatorWeight 1 j : ℂ)⁻¹) * center e ((diff e ^ j) g) := by
  rw [extract,LinearMap.smul_apply,LinearMap.comp_apply,← C_mul']
  rfl

theorem extract_pairing (e : Edge) (n j k : ℕ) (g : P 4) :
    pairing (k+n) (directed e n 0 k) (extract e j g) =
      pairing (k+n+j) (directed e n j k) g / (oscillatorWeight 1 j : ℂ) := by
  rw [extract_eq,pairing_mul,pairing_center,centered_ket,pairing_diff,directed_mul,
    inv_mul_eq_div]

theorem extract_orthogonal (e : Edge) (d n r j k : ℕ) (hr : 0 < r) (g : P 4) :
    pairing d (directed e n r k) (extract e j g) = 0 := by
  rw [extract_eq,pairing_mul,pairing_center,← directed_mul e n r k,map_mul,map_pow,
    center_line,zero_pow hr.ne',zero_mul,pairing,map_zero,inner_zero_left,zero_div,mul_zero]

end
end FQHEResearch.StaticD06
