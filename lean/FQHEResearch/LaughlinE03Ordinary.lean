import FQHEResearch.LaughlinE03FrameMoment
import FQHEResearch.LaughlinE03ShiftMoment
import Mathlib.LinearAlgebra.Vandermonde

/-! Alternating tests on the cubic Vandermonde and the fourth power. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open MvPolynomial Matrix Equiv

variable {R : Type*} [CommRing R] {n : ℕ}

theorem delta_eq_det (n : ℕ) (R : Type*) [CommRing R] :
    delta n R = (Matrix.vandermonde (fun i : Fin n => (X i : Many n R))).det := by
  rw [Matrix.det_vandermonde, delta]
  have hl (i : Fin n) : Finset.Iio i = Finset.univ.filter (fun j => j < i) := by
    ext j; simp
  have hr (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j; simp
  simp_rw [hl, hr, Finset.prod_filter]
  exact Finset.prod_comm

theorem delta_perm (σ : Perm (Fin n)) :
    rename σ (delta n R) = ((Perm.sign σ : ℤ) : Many n R) * delta n R := by
  let V := (Matrix.vandermonde (fun i : Fin n => (X i : Many n R))).transpose
  have h : delta n R = V.det := by simp [V, delta_eq_det]
  rw [h]
  change (rename σ).toRingHom V.det = _
  rw [RingHom.map_det]
  have he : (rename σ).toRingHom.mapMatrix V = V.submatrix id σ := by
    ext i j : 1
    change rename σ ((X j : Many n R)^i.val) = (X (σ j) : Many n R)^i.val
    rw [map_pow, rename_X]
  rw [he, Matrix.det_permute']

theorem cube_perm (σ : Perm (Fin n)) :
    rename σ (delta n R ^ 3) =
      C (((Perm.sign σ : ℤ) : R)) * delta n R ^ 3 := by
  have he : ((Perm.sign σ : ℤ) : Many n R)^2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [map_pow, delta_perm, mul_pow, pow_succ _ 2, he, one_mul, map_intCast]

def ordinary (p : Fin n → Polynomial R) : Matrix (Fin n) (Fin n) (Many n R) :=
  Matrix.of fun i j => atVar j (p i)

theorem ordinary_det (p : ℕ → Polynomial R) (hp : ∀ i < n, (p i).natDegree < n) :
    (ordinary (fun i : Fin n => p i.val)).det = C (rows n p).det * delta n R := by
  let V := Matrix.vandermonde (fun i : Fin n => (X i : Many n R))
  have he : ordinary (fun i : Fin n => p i.val) = C.mapMatrix (rows n p) * V.transpose := by
    ext i j : 1
    change atVar j (p i.val) = _
    rw [(p i.val).as_sum_range' n (hp i.val i.isLt), map_sum, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [atVar, V, rows]
  rw [he, det_mul, det_transpose, RingHom.map_det, delta_eq_det]

theorem ordinary_moment (S : Test R) (p : Fin n → Polynomial R) :
    moment (fun _ => S) ((ordinary p).det * delta n R ^ 3) =
      (Fintype.card (Perm (Fin n)) : R) *
        moment (fun i => testMul S (p i)) (delta n R ^ 3) := by
  rw [Matrix.det_apply', Finset.sum_mul, map_sum]
  have he (σ : Perm (Fin n)) :
      moment (fun _ => S) ((((Perm.sign σ : ℤ) : Many n R) * ∏ i, ordinary p (σ i) i) *
        delta n R ^ 3) = moment (fun i => testMul S (p i)) (delta n R ^ 3) := by
    rw [mul_assoc, ← map_intCast (C : R →+* Many n R), moment_C]
    simp only [ordinary, Matrix.of_apply]
    rw [moment_perm S p σ, cube_perm, mul_left_comm, moment_C, moment_insert, ← mul_assoc,
      ← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, Int.cast_one, one_mul]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end FQHEResearch.LaughlinE03