import FQHEResearch.LaughlinE03Contraction
import FQHEResearch.LaughlinE03Isotropic

/-! The alternating contraction of product moments reduces to the
mixed determinant when the first half of the basis is isotropic. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Sum Equiv

variable {ι : Type*}

def orient (A : ι ⊕ ι → ι ⊕ ι → R) : ι ⊕ ι → ι ⊕ ι → R
  | _, inl _ => 0
  | inl i, inr j => A (inl i) (inr j) - A (inr j) (inl i)
  | inr i, inr j => A (inr i) (inr j)

theorem orient_skew (A : ι ⊕ ι → ι ⊕ ι → R) (h : ∀ i j, A (inl i) (inl j) = A (inl j) (inl i))
    (x y : ι ⊕ ι) : A x y - A y x = orient A x y - orient A y x := by
  rcases x with i|i <;> rcases y with j|j <;> simp [orient, h i j]

def dualEntry (S : Polynomial R →ₗ[R] R) (p : ι ⊕ ι → Polynomial R) (x y : ι ⊕ ι) :=
  S (derivative (p x) * p y)

theorem dual_skew (S : Polynomial R →ₗ[R] R) (p : ι ⊕ ι → Polynomial R) (x y : ι ⊕ ι) :
    dualEntry S p x y - dualEntry S p y x = wr S (p x) (p y) := by
  rw [dualEntry, dualEntry, ← map_sub, wr, mul_comm (derivative (p y))]

theorem deBruijn [Fintype ι] [DecidableEq ι] (S : Polynomial R →ₗ[R] R) (p : ι ⊕ ι → Polynomial R)
    (h : ∀ i j, wr S (p (inl i)) (p (inl j)) = 0) :
    contraction (dualEntry S p) = (Fintype.card (Perm ι) : R) *
      (Matrix.of fun i j => wr S (p (inl i)) (p (inr j))).det := by
  have he (i j : ι) : dualEntry S p (inl i) (inl j) = dualEntry S p (inl j) (inl i) :=
    sub_eq_zero.mp ((dual_skew _ _ _ _).trans (h i j))
  rw [contraction_eq _ _ (orient_skew _ he), triangular_contraction _ (by intro x i; cases x <;> rfl)]
  simp only [orient, dual_skew]

end FQHEResearch.LaughlinE03