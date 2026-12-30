import FQHEResearch.LaughlinE02Basis

/-! The actual Schur coefficient matrix, characterized uniquely by
reconstruction of the orbital block as in (X.D). -/

open MvPolynomial Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

def coordinates (e : Layout N a b) (A B : ℕ) (d : ℤ) :=
  reader a A d * block e 2 A B d * (reader b B d)ᵀ

theorem recover_left (e : Layout N a b) (A B : ℕ) (d : ℤ) :
    schurWindow a A d * reader a A d * block e 2 A B d = block e 2 A B d := by
  classical
  ext x y
  obtain ⟨f,hf,he⟩ := slice_factor e 2 (by decide) (flip (flux 2 N) y.val)
  have hy : (block e 2 A B d).col y ∈ LinearMap.range (schurWindow a A d).mulVecLin := by
    convert window_in_span A d f hf using 1
    funext z
    rw [col_apply, block, of_apply, ← coeff_separate, ← he]
    rfl
  obtain ⟨v,hv⟩ := hy
  change schurWindow a A d *ᵥ v = _ at hv
  have hr : schurWindow a A d * (reader a A d * schurWindow a A d) = schurWindow a A d := by
    rw [reader_schur, Matrix.mul_one]
  change ((schurWindow a A d * reader a A d) *ᵥ (block e 2 A B d).col y) x =
    (block e 2 A B d).col y x
  rw [← hv, mulVec_mulVec, Matrix.mul_assoc, hr]

theorem recover_right (e : Layout N a b) (h : A+B = flux 2 N + 1) (d : ℤ) :
    block e 2 A B d * (schurWindow b B d * reader b B d)ᵀ = block e 2 A B d := by
  have he := recover_left (opposite e) B A d
  rw [block_reflect e h, Matrix.mul_smul] at he
  have hr := smul_right_injective _ (pow_ne_zero 2 (parity_ne (Fin.revPerm (n := N)))) he
  simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hr

theorem schur_reconstruct (e : Layout N a b) (h : A+B = flux 2 N + 1) (d : ℤ) :
    schurWindow a A d * coordinates e A B d * (schurWindow b B d)ᵀ = block e 2 A B d := by
  rw [coordinates, ← Matrix.mul_assoc, ← Matrix.mul_assoc, recover_left,
    Matrix.mul_assoc, ← transpose_mul, recover_right e h]

theorem schur_unique (e : Layout N a b) (M : Matrix (Label a A d) (Label b B d) ℂ)
    (h : schurWindow a A d * M * (schurWindow b B d)ᵀ = block e 2 A B d) :
    M = coordinates e A B d := by
  classical
  rw [coordinates, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, reader_schur,
    Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, reader_schur, transpose_one, Matrix.mul_one]

end FQHEResearch.Laughlin.Boson
