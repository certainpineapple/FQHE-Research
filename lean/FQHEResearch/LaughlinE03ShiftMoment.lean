import FQHEResearch.LaughlinE03Moment
import Mathlib.Algebra.MvPolynomial.Rename

/-! Multiplication before applying the product functional, and invariance
of identical one-variable tests under relabelling. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open MvPolynomial Equiv

variable {R : Type*} [CommRing R] {n : ℕ}

def testMul (S : Test R) (p : Polynomial R) : Test R := S.comp (LinearMap.mulLeft _ p)

theorem prod_mono (d : Fin n →₀ ℕ) (c : R) :
    monomial d c = C c * ∏ i, X i ^ d i := by
  rw [monomial_eq]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    simp [show d i = 0 by simpa using hi]

theorem moment_insert (S : Test R) (p : Fin n → Polynomial R) (f : Many n R) :
    moment (fun _ => S) ((∏ i, atVar i (p i)) * f) = moment (fun i => testMul S (p i)) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, hf, hg]
  | monomial d c =>
    rw [moment_mono, prod_mono, mul_left_comm, moment_C, ← Finset.prod_mul_distrib]
    have he (i : Fin n) : (atVar i (p i) * X i ^ d i : Many n R) =
        atVar i (p i * Polynomial.X ^ d i) := by
      simp [atVar]
    simp_rw [he]
    rw [moment_product]
    rfl

theorem moment_rename (S : Test R) (σ : Perm (Fin n)) (f : Many n R) :
    moment (fun _ => S) (rename σ f) = moment (fun _ => S) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial d c =>
    rw [rename_monomial, moment_mono, moment_mono]
    congr 1
    exact Fintype.prod_equiv σ.symm _ _ (fun i => by
      rw [Finsupp.mapDomain_equiv_apply])

theorem moment_perm (S : Test R) (p : Fin n → Polynomial R) (σ : Perm (Fin n))
    (f : Many n R) :
    moment (fun _ => S) ((∏ i, atVar i (p (σ i))) * f) =
      moment (fun _ => S) ((∏ i, atVar i (p i)) * rename σ f) := by
  rw [← moment_rename S σ ((∏ i, atVar i (p (σ i))) * f), map_mul, map_prod]
  have he (i : Fin n) : (rename σ).comp (atVar (R := R) i) = atVar (R := R) (σ i) := by
    apply Polynomial.algHom_ext
    simp [atVar]
  congr 2
  exact Fintype.prod_equiv σ _ _ (fun i => DFunLike.congr_fun (he i) _)

end FQHEResearch.LaughlinE03