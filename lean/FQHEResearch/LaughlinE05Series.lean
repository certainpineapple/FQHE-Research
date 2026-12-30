import FQHEResearch.LaughlinE04Series
import FQHEResearch.LaughlinE05Threshold
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.MvPolynomial.CommRing

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 PowerSeries
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}

def complete (x : Fin a → R) : PowerSeries R := ∏ i, back (x i)
def row (x : Fin a → R) (r n : ℕ) : R := coeff R n (complete x ^ r)

theorem complete_map (f : R →+* S) (x : Fin a → R) :
    map f (complete x) = complete (f ∘ x) := by
  unfold complete
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  ext n
  rw [coeff_map, coeff_back, coeff_back, map_pow]
  rfl

@[simp] theorem row_zero (x : Fin a → R) (r : ℕ) : row x r 0 = 1 := by
  simp [row, complete, coeff_zero_eq_constantCoeff_apply, map_prod, back]

theorem row_map (f : R →+* S) (x : Fin a → R) (r n : ℕ) :
    f (row x r n) = row (f ∘ x) r n := by
  rw [row, ← coeff_map, map_pow, complete_map, row]

theorem coeff_back_pow (x : R) (r n : ℕ) :
    coeff R n (back x ^ (r+1)) = x ^ n * ((r+n).choose r : R) := by
  have h : back x = rescale x (mk 1) := by
    ext i
    simp [coeff_rescale]
  rw [h, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]

open Polynomial in
def axis (K : Type) [CommRing K] (i : Fin a) :
    MvPolynomial (Fin a) K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0)

theorem axis_complete (K : Type) [CommRing K] (i : Fin a) :
    map (axis K i) (complete MvPolynomial.X) = back Polynomial.X := by
  rw [complete_map, complete, Finset.prod_eq_single i]
  · simp [axis]
  · intro j _ hij
    have he : back (0 : Polynomial K) = 1 := by
      ext n
      cases n <;> simp
    simpa [axis,hij] using he
  · simp

theorem axis_row (K : Type) [CommRing K] (i : Fin a) (r n : ℕ) :
    axis K i (row MvPolynomial.X (r+1) n) =
      Polynomial.X ^ n * ((r+n).choose r : Polynomial K) := by
  rw [row, ← coeff_map, map_pow, axis_complete, coeff_back_pow]

theorem axis_separates (K : Type) [CommRing K] [CharZero K] {r ℓ : ℕ}
    (hr : 2 ≤ r) (ha : Separates r ℓ a) :
    ¬ tail (row MvPolynomial.X r) (firstIndex r ℓ a) ≤
      lower (row (MvPolynomial.X (σ := Fin a) (R := K)) 1) (row MvPolynomial.X r) r ℓ a := by
  let i : Fin a := ⟨0, by have := ha.1; omega⟩
  cases r with
  | zero => omega
  | succ r =>
    intro ht
    refine new_generator (axis K i) ?_ ?_ ?_ ha.2.2.1 ha.2.2.2
      (ht (mem_tail _ le_rfl))
    · intro n
      rw [show 1 = 0+1 from rfl, axis_row]
      simp
    · intro n
      rw [axis_row]
      exact dvd_mul_right _ _
    · intro n
      rw [axis_row, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp [Nat.choose_pos (Nat.le_add_right r n) |>.ne']

end
end FQHEResearch.LaughlinE05
