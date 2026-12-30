import FQHEResearch.StaticD02SliceFormula

/-! On the antiholomorphic diagonal only the symmetric and skew components occur. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def diag (A : Fin 2 → Fin 2 → ℂ) (w : ℂ) :=
  A 0 0 + (A 0 1 + A 1 0) * w + A 1 1 * w ^ 2

def antiTest (E : Fin 2 → Fin 2 → ℂ) (e : Pair n) (s : Sample n) (M : ℕ) :=
  form E (basisAt e s M e.val.1) (basisAt e s M e.val.2)

theorem anti_zero (E : Fin 2 → Fin 2 → ℂ) (e : Pair n) (M : ℕ)
    {s : Sample n} {z : Fin n → ℂ} (hs : Chart s z) :
    (antiTest E e s M).coeff 0 =
      star (uAt s e.val.1) ^ 2 * diag E (star (z e.val.1)) := by
  have h := e.prop.ne'
  simp only [antiTest, form, Fin.sum_univ_two, coeff_add, coeff_C_mul, mul_coeff_zero,
    basisAt, au, av, frame, if_true, if_neg h, if_neg (show (1 : Fin 2) ≠ 0 by decide),
    coeff_sub, coeff_C_zero, coeff_X_zero, mul_zero, (hs _).2, star_mul, diag]
  ring

theorem anti_one (E : Fin 2 → Fin 2 → ℂ) (e : Pair n) (s : Sample n) (M : ℕ) :
    (antiTest E e s M).coeff 1 = scale M * (E 0 1 - E 1 0) := by
  have h := e.prop.ne'
  simp only [antiTest, form, Fin.sum_univ_two, coeff_add, coeff_C_mul, mul_coeff_one,
    basisAt, au, av, frame, if_true, if_neg h, if_neg (show (1 : Fin 2) ≠ 0 by decide),
    coeff_sub, coeff_C_zero, coeff_C_succ, coeff_X_zero, coeff_X_one, mul_zero]
  calc
    _ = scale M * (E 0 1 - E 1 0) *
        (uAt s e.val.1 * star (uAt s e.val.1) + vAt s e.val.1 * star (vAt s e.val.1)) := by ring
    _ = _ := by rw [unit_at, mul_one]

/-- The order-0 test rules out the diagonal. Order 1 tests the skew part,
except for p=1 when exchange symmetry already removes it. -/
theorem slice_tests (T : Table n m) (hT : T ∈ sector (p+1) n m)
    (e : Pair n) {M : ℕ} (hM : 0 < M) {s : Sample n} {z : Fin n → ℂ}
    (hs : Chart s z) (hv : Vanish (p+1) (pairAt M e s T)) :
    let E := entry T e z (fun i => star (z i))
    diag E (star (z e.val.1)) = 0 ∧ E 0 1 = E 1 0 := by
  let E := entry T e z (fun i => star (z i))
  have hz (b : ℕ) (hb : b < p+1) : (antiTest E e s M).coeff b = 0 := by
    have he := hv 0 b (by omega)
    rw [pair_form T e M hs, coeff_C_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (prefactor_ne _ _ hs)
  constructor
  · have he := hz 0 (by omega)
    rw [anti_zero E e M hs] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (star_ne_zero.mpr (hs _).1))
  · by_cases hp : p = 0
    · subst p; exact entry_symmetric T hT e _ _
    have he := hz 1 (by omega)
    rw [anti_one] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (inv_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne')))

end
end FQHEResearch.StaticD02
