import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Paper I, A10. Dual form of Hermite interpolation. We eliminate
one jet at a time without choosing coordinates for the dual space. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {d r i : ℕ} {x : ℂ} {L : ℂ[X] →ₗ[ℂ] ℂ}

/-- At a fixed power of the local coordinate, any one test with a
nonzero leading term suffices, once the next order is known. -/
theorem eliminate_jet (hi : i ≤ d) {p : ℂ[X]} (hp : p.natDegree ≤ d-i)
    (hx : p.eval x ≠ 0) (h : L ((X-C x)^i * p) = 0)
    (next : i < d → ∀ q : ℂ[X], q.natDegree ≤ d-(i+1) → L ((X-C x)^(i+1)*q) = 0)
    (g : ℂ[X]) (hg : g.natDegree ≤ d-i) : L ((X-C x)^i * g) = 0 := by
  let a := C (p.eval x)*g - C (g.eval x)*p
  have ha : a.natDegree ≤ d-i := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hg) ((natDegree_C_mul_le _ _).trans hp))
  have hdiv : X-C x ∣ a := dvd_iff_isRoot.mpr (by
    simp only [IsRoot, a, eval_sub, eval_mul, eval_C]
    ring)
  obtain ⟨q,hq⟩ := hdiv
  have hz : L ((X-C x)^i * a) = 0 := by
    rw [hq, ← mul_assoc, ← pow_succ]
    by_cases h0 : q = 0
    · simp [h0]
    rw [hq, natDegree_mul (X_sub_C_ne_zero x) h0, natDegree_X_sub_C] at ha
    exact next (by omega) q (by omega)
  rw [show (X-C x)^i * a =
      p.eval x • ((X-C x)^i * g) - g.eval x • ((X-C x)^i * p) by
        simp only [a, smul_eq_C_mul]; ring,
    map_sub, map_smul, map_smul, h, smul_zero, sub_zero, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hx

/-- Triangular elimination on the degree ≤ d polynomials. -/
theorem eliminate_from (hr : r ≤ d)
    (tests : ∀ i, r ≤ i → i ≤ d → ∃ p : ℂ[X], p.natDegree ≤ d-i ∧
      p.eval x ≠ 0 ∧ L ((X-C x)^i*p) = 0) :
    ∀ g : ℂ[X], g.natDegree ≤ d-r → L ((X-C x)^r*g) = 0 := by
  induction hr using Nat.decreasingInduction with
  | self =>
    obtain ⟨p,hp,hx,h⟩ := tests d le_rfl le_rfl
    exact eliminate_jet le_rfl hp hx h (fun hd => False.elim (lt_irrefl _ hd))
  | of_succ i hi ih =>
    obtain ⟨p,hp,hx,h⟩ := tests i le_rfl hi.le
    exact eliminate_jet hi.le hp hx h (fun _ => ih
      (fun j hj => tests j (Nat.le_of_succ_le hj)))

/-- Two different points force the remaining order-r jets to vanish. -/
theorem eliminate_two {y : ℂ} (hne : x ≠ y) (hd : 2*r ≤ d)
    (hx : ∀ g : ℂ[X], g.natDegree ≤ d-r → L ((X-C x)^r * g) = 0)
    (hy : ∀ g : ℂ[X], g.natDegree ≤ d-r → L ((X-C y)^r * g) = 0) :
    ∀ g : ℂ[X], g.natDegree ≤ d → L g = 0 := by
  have h := eliminate_from (L:=L) (x:=x) (Nat.zero_le d) (by
    intro i _ hi
    by_cases hri : r ≤ i
    · refine ⟨1, by simp, by simp, ?_⟩
      rw [mul_one, ← Nat.add_sub_of_le hri, pow_add]
      exact hx _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega)
    · refine ⟨(X-C y)^r, ?_, ?_, ?_⟩
      · rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega
      · simpa using pow_ne_zero r (sub_ne_zero.mpr hne)
      · rw [mul_comm]
        exact hy _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega))
  simpa using h

end
end FQHEResearch.JainA10Separation
