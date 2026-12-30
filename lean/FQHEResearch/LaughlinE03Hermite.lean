import FQHEResearch.LaughlinE03Compose
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A change of polynomial rows in an evaluation-and-derivative matrix. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Sum

abbrev Pair (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ}

def double (n : ℕ) : Pair n ≃ Fin (2*n) := by
  let f : Pair n → Fin (2*n) := Sum.elim
    (fun i => ⟨2*i.val+1,by omega⟩) (fun i => ⟨2*i.val,by omega⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · rintro (i|i) (j|j) h <;> have he := congrArg Fin.val h <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr] at he
    · exact congrArg inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg inr (Fin.ext (by omega))
  · simp [two_mul]

def point (x : Fin n → R) (j : Pair n) : Polynomial R →ₗ[R] R :=
  match j with
  | inl i => (leval (x i)).comp derivative
  | inr i => leval (x i)

def frame (x : Fin n → R) (p : Pair n → Polynomial R) : Matrix (Pair n) (Pair n) R :=
  Matrix.of fun i j => point x j (p i)

def coords (p : Pair n → Polynomial R) : Matrix (Pair n) (Pair n) R :=
  Matrix.of fun i j => (p i).coeff (double n j).val

def confluent (x : Fin n → R) := frame x (fun i => X^(double n i).val)

theorem frame_eq (x : Fin n → R) (p : Pair n → Polynomial R)
    (hp : ∀ i, (p i).natDegree < 2*n) :
    frame x p = coords p * confluent x := by
  ext i j
  rw [Matrix.mul_apply]
  change point x j (p i) = _
  conv_lhs => rw [(p i).as_sum_range' _ (hp i), map_sum, ← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (double n)
  intro k
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  rfl

theorem det_order (M : Matrix (Pair n) (Pair n) R)
    (h : ∀ i j, double n j < double n i → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [← det_submatrix_equiv_self (double n).symm, det_of_upperTriangular]
  · exact Equiv.prod_comp (double n).symm (fun i => M i i)
  · intro i j hij
    apply h
    simpa using (show j < i from hij)

theorem coords_unit (p : Pair n → Polynomial R)
    (hp : ∀ i, (p i).natDegree ≤ (double n i).val)
    (hc : ∀ i, (p i).coeff (double n i).val = 1) : (coords p).det = 1 := by
  rw [← Matrix.det_transpose, det_order]
  · exact Finset.prod_eq_one fun i _ => hc i
  · exact fun i j h => coeff_eq_zero_of_natDegree_lt ((hp j).trans_lt h)

end FQHEResearch.LaughlinE03