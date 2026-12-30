import FQHEResearch.LaughlinE02Mixed

/-! A complementary-minor identity over a commutative ring, proved
by replacing one set of columns by the corresponding identity columns. -/

open Matrix
namespace FQHEResearch.Laughlin.Boson

variable {a b : ℕ} {R : Type} [CommRing R]
local notation "I" => Fin a ⊕ Fin b

theorem jacobi (G F : Matrix I I R) (h : G*F = 1) :
    F.det * (G.submatrix Sum.inr Sum.inr).det = (F.submatrix Sum.inl Sum.inl).det := by
  let X : Matrix I I R := Matrix.of fun i j => Sum.elim
    (fun k => F i (.inl k)) (fun l => (1 : Matrix I I R) i (.inr l)) j
  let Y : Matrix I I R := Matrix.of fun i j => Sum.elim
    (fun k => (1 : Matrix I I R) i (.inl k)) (fun l => G i (.inr l)) j
  have hm : G * X = Y := by
    ext i j
    cases j with
    | inl k =>
      have he := congrArg (fun M : Matrix I I R => M i (.inl k)) h
      exact he
    | inr l =>
      have he := congrArg (fun M : Matrix I I R => M i (.inr l)) (Matrix.mul_one G)
      exact he
  have hx : X = Matrix.fromBlocks (F.submatrix Sum.inl Sum.inl) 0
      (F.submatrix Sum.inr Sum.inl) 1 := by
    ext i j
    cases i <;> cases j <;> simp [X, one_apply]
  have hy : Y = Matrix.fromBlocks 1 (G.submatrix Sum.inl Sum.inr) 0
      (G.submatrix Sum.inr Sum.inr) := by
    ext i j
    cases i <;> cases j <;> simp [Y, one_apply]
  have he := congrArg Matrix.det hm
  rw [det_mul, hx, hy, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    det_one, det_one, mul_one, one_mul] at he
  rw [← he, ← mul_assoc, mul_comm F.det G.det, ← det_mul, h, det_one, one_mul]

end FQHEResearch.Laughlin.Boson
