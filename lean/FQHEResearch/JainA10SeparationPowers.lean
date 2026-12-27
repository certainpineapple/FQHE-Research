import FQHEResearch.JainA10SeparationDivision

/-! Paper I, (A.8)–(A.11). Polarizing a linear functional on ℂ[Z] by
a pencil of powers, with an arbitrary finite exceptional set. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {d j : ℕ}

def pencil (L : ℂ[X] →ₗ[ℂ] ℂ) (d : ℕ) (A B : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C ((d.choose j : ℂ) * L (A^(d-j) * B^j)) * X^j

theorem eval_pencil (L : ℂ[X] →ₗ[ℂ] ℂ) (d : ℕ) (A B : ℂ[X]) (t : ℂ) :
    (pencil L d A B).eval t = L ((A + C t * B)^d) := by
  rw [pencil, eval_finset_sum, add_comm A, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (C t * B)^j * A^(d-j) * (d.choose j : ℂ[X]) =
      ((d.choose j : ℂ)*t^j) • (A^(d-j)*B^j) := by
    rw [smul_eq_C_mul, map_mul, map_natCast, map_pow, mul_pow]
    ring
  rw [h, map_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem coeff_pencil (L : ℂ[X] →ₗ[ℂ] ℂ) (A B : ℂ[X]) (hj : j ≤ d) :
    (pencil L d A B).coeff j = (d.choose j : ℂ) * L (A^(d-j) * B^j) := by
  rw [pencil, finset_sum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X_pow, if_neg hij.symm, mul_zero]

theorem choose_ne (hj : j ≤ d) : (d.choose j : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos hj).ne'

theorem by_monomials {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L G : ℂ[X] →ₗ[ℂ] E) (h : ∀ j ≤ d, L (X^j) = G (X^j))
    (p : ℂ[X]) (hp : p.natDegree ≤ d) : L p = G p := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← smul_eq_C_mul, map_smul, map_smul, h i (by
    have := Finset.mem_range.mp hi
    omega)]

/-- The powers (1 + t Z)^d with t running over any infinite set separate
dual vectors, even after removing the poles of a rational substitution. -/
theorem by_powers (L G : ℂ[X] →ₗ[ℂ] ℂ) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ t ∈ S, L ((1+C t*X)^d) = G ((1+C t*X)^d))
    (p : ℂ[X]) (hp : p.natDegree ≤ d) : L p = G p := by
  have he : pencil L d 1 X = pencil G d 1 X :=
    eq_of_infinite_eval_eq _ _ (hS.mono (fun t ht => by
      simp only [Set.mem_setOf_eq, eval_pencil, h t ht]))
  refine by_monomials L G (d:=d) ?_ p hp
  intro j hj
  have hc := congrArg (fun q : ℂ[X] => q.coeff j) he
  simp only [coeff_pencil _ _ _ hj, one_pow, one_mul] at hc
  exact mul_left_cancel₀ (choose_ne hj) hc

/-- Extending a family of columns to a linear map. -/
def columns {E : Type*} [AddCommGroup E] [Module ℂ E] (v : ℕ → E) : ℂ[X] →ₗ[ℂ] E :=
  Polynomial.lsum (fun j => LinearMap.toSpanSingleton ℂ E (v j))

theorem columns_X {E : Type*} [AddCommGroup E] [Module ℂ E] (v : ℕ → E) (j : ℕ) :
    columns v (X^j) = v j := by
  change (X^j : ℂ[X]).sum (fun i a => a • v i) = v j
  simp [Polynomial.sum, support_X_pow, coeff_X_pow]

end
end FQHEResearch.JainA10Separation
