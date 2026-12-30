import FQHEResearch.LaughlinE03Newton
import FQHEResearch.LaughlinE03Moment
import FQHEResearch.LaughlinE03DeBruijn

/-! Confluent Vandermonde integration with a general finite moment. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Equiv Sum

variable {n : ℕ}

def liftFrame (p : Pair n → Polynomial R) : Matrix (Pair n) (Pair n) (Many n R) :=
  frame MvPolynomial.X (fun i => (p i).map MvPolynomial.C)

def delta (n : ℕ) (R : Type*) [CommRing R] : Many n R :=
  ∏ i, ∏ j ∈ Finset.Iio i, (MvPolynomial.X i - MvPolynomial.X j)

theorem frame_det (p : Pair n → Polynomial R) (hp : ∀ i, (p i).natDegree < 2*n) :
    (liftFrame p).det = MvPolynomial.C (coords p).det * delta n R ^ 4 := by
  have he : coords (fun i => (p i).map (MvPolynomial.C : R →+* Many n R)) =
      MvPolynomial.C.mapMatrix (coords p) := by
    ext i j : 1
    exact coeff_map _ _
  rw [liftFrame, frame_eq _ _ (fun i => natDegree_map_le.trans_lt (hp i)), det_mul,
    he, confluent_det, RingHom.map_det]
  rfl

theorem lift_left (p : Pair n → Polynomial R) (x : Pair n) (i : Fin n) :
    liftFrame p x (inl i) = atVar i (derivative (p x)) := by
  change eval (MvPolynomial.X i) (derivative ((p x).map MvPolynomial.C)) = _
  rw [derivative_map, eval_map, atVar, aeval_def]
  rfl

theorem lift_right (p : Pair n → Polynomial R) (x : Pair n) (i : Fin n) :
    liftFrame p x (inr i) = atVar i (p x) := by
  change eval (MvPolynomial.X i) ((p x).map MvPolynomial.C) = _
  rw [eval_map, atVar, aeval_def]
  rfl

theorem frame_moment (S : Test R) (p : Pair n → Polynomial R) :
    moment (fun _ : Fin n => S) (liftFrame p).det = contraction (dualEntry S p) := by
  rw [Matrix.det_apply', map_sum, contraction]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (MvPolynomial.C : R →+* Many n R), moment_C,
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp only [lift_left, lift_right, ← map_mul]
  rw [moment_product]
  rfl

theorem ordinary_to_mixed (S : Test R) (p : Pair n → Polynomial R)
    (hp : ∀ i, (p i).natDegree < 2*n)
    (h : ∀ i j, wr S (p (inl i)) (p (inl j)) = 0) :
    (coords p).det * moment (fun _ : Fin n => S) (delta n R ^ 4) =
      (Fintype.card (Perm (Fin n)) : R) *
        (Matrix.of fun i j => wr S (p (inl i)) (p (inr j))).det := by
  rw [← moment_C, ← frame_det p hp, frame_moment, deBruijn S p h]

end FQHEResearch.LaughlinE03