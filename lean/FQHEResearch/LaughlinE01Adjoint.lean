import FQHEResearch.LaughlinE01Pairing

/-! The finite coefficient version of integration by parts. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s r : ℕ} {i j : Fin s}

private theorem pair_oriented (hr : 0 < r) (L : ℕ) (h : i ≠ j) (f g : P s) :
    pairing r L (pairOp 1 i j f) g + pairing r L f (pairOp Fin.revPerm i j g) =
      top L (2 * X i * reduced r i j * f * g) := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · simpa [pairOp, Fin.rev_lt_rev, hlt, not_lt.mpr hlt.le] using pair_adjoint hr L h f g
  · rw [pairing_comm, pairing_comm r L f, add_comm, mul_right_comm _ f g]
    simpa [pairOp, Fin.rev_lt_rev, hlt, not_lt.mpr hlt.le] using pair_adjoint hr L h g f

theorem euler_weight (r : ℕ) (i : Fin s) :
    euler i (Δ s ^ (2*r)) =
      (r : ℂ) • ∑ j ∈ others i, 2 * X i * reduced r i j := by
  rw [euler, pderiv_pow, derivative_delta, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [reduced, Algebra.smul_def, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The sum of the two opposite operators is just the top exponent,
in the pairing defined by the even Laughlin weight. -/
theorem adjoint (hr : 0 < r) (L : ℕ) (i : Fin s) (f g : P s) :
    pairing r L (op 1 r i f) g + pairing r L f (op Fin.revPerm r i g) =
      (L : ℂ) * pairing r L f g := by
  have h : ∀ j ∈ others i, pairing r L (pairOp 1 i j f) g +
      pairing r L f (pairOp Fin.revPerm i j g) = top L (2 * X i * reduced r i j * f * g) :=
    fun j hj => pair_oriented hr L ((mem_others i j).mp hj).symm f g
  have he (w : Perm (Fin s)) (p : P s) :
      op w r i p = euler i p + (r : ℂ) • ∑ j ∈ others i, pairOp w i j p := rfl
  rw [he, he]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply]
  rw [add_add_add_comm, ← smul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl h,
    pairing_apply, pairing_apply, pairing_apply, ← top_euler L i, euler_mul, euler_mul,
    euler_weight, add_mul, smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.sum_mul,
    map_add, map_add, map_smul, map_sum]
  abel

end FQHEResearch.Laughlin
