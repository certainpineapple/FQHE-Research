import FQHEResearch.JainA10SeparationTaylor
import FQHEResearch.JainA10SeparationLift

/-! Explicit Taylor representation of the orbit polynomial (A.11). -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {q F d m r j : ℕ}

theorem coeff_affine_pow (a b : ℂ) (hj : j ≤ d) :
    ((C a + C b*X)^d).coeff j = (d.choose j : ℂ)*b^j*a^(d-j) := by
  rw [add_comm, add_pow, finset_sum_coeff,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp only [mul_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow,
      if_pos rfl, if_true]
    ring
  · intro i _ hi
    simp only [mul_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow,
      if_neg hi.symm, mul_zero, zero_mul]

theorem jet_affine_pow (x t : ℂ) (hj : j ≤ d) :
    jet x j ((1+C t*X)^d) = (d.choose j : ℂ)*t^j*(1+t*x)^(d-j) := by
  rw [jet_apply, pow_comp, add_comp, one_comp, mul_comp, C_comp, X_comp]
  have h : 1+C t*(X+C x) = C (1+t*x)+C t*X := by rw [map_add,map_one,map_mul]; ring
  rw [h,coeff_affine_pow _ _ hj]

def jetColumn (d j : ℕ) (x : ℂ) : ℂ[X] := X^j*(1+C x*X)^(d-j)

/-- Explicit expansion of a pencil into the columns of (A.11).
The binomial normalization of Taylor jets is absorbed in c. -/
theorem pencil_expansion {w : Fin (q+1) → ℂ} {L : ℂ[X] →ₗ[ℂ] ℂ}
    (hw : Function.Injective w) (hr : (q+1)*r ≤ d)
    (hL : ∀ p : ℂ[X], p.natDegree ≤ d-(q+1)*r → L (nodes w r * p) = 0) :
    ∃ c : Fin (q+1) × Fin r → ℂ,
      pencil L d 1 X = ∑ i, ∑ j : Fin r, C (c (i,j))*jetColumn d j.val (w i) := by
  obtain ⟨b,hb⟩ := jet_expansion hw hL
  refine ⟨fun a => b a * (d.choose a.2.val : ℂ), ?_⟩
  apply eq_of_infinite_eval_eq
  refine (infinite_affine 0).mono ?_
  intro t _
  have h : (1+C t*X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd : ((1+C t*X)^d).natDegree ≤ d := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left d h
  rw [Set.mem_setOf_eq, eval_pencil, hb _ hd, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ d := by rw [Nat.succ_mul] at hr; omega
  rw [jet_affine_pow _ _ hj]
  simp only [jetColumn,eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one]
  ring

theorem orbit_expansion {u : JainA02FluxBasis.FluxSpace q F}
    (hu : Channel m u) (hd : d+2*m = (q+1)*F) (hr : (q+1)*r ≤ d)
    (hz : ∀ w, Function.Injective w → (∀ i, w i ≠ 0) →
      MvPolynomial.eval w (lift d u (nodes w r)).val = 0)
    {w : Fin (q+1) → ℂ} (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0) :
    ∃ c : Fin (q+1) × Fin r → ℂ,
      orbit F w u.val = ∑ i, ∑ j : Fin r, C (c (i,j))*jetColumn d j.val (w i) := by
  rw [← pencil_orbit hu hd]
  exact pencil_expansion hw hr (separated_inputs (lift_powers hu hd) hr hz hw hn)

end
end FQHEResearch.JainA10Separation
