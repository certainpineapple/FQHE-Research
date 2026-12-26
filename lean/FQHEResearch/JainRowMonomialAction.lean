import FQHEResearch.JainRowDerivativeLoss
import FQHEResearch.JainProjectedCoefficient
import Mathlib.Algebra.MvPolynomial.CommRing

open scoped BigOperators
namespace FQHEResearch.JainRowMonomialAction
open FQHEResearch.JainRowDerivativeLoss

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
variable (D : V → MvPolynomial V R → MvPolynomial V R) (L : PartialLaws D)

noncomputable def productTerm (d : V → ℕ) (w : R) : MvPolynomial V R :=
  MvPolynomial.C w*∏ i,(MvPolynomial.X i : MvPolynomial V R)^(d i)

theorem productTerm_monomial (d : V → ℕ) (w : R) :
    productTerm d w=MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) w := by
  classical
  unfold productTerm
  rw [MvPolynomial.monomial_eq,Finsupp.prod]
  congr 1
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : (Finsupp.equivFunOnFinite.symm d) i=0 := Finsupp.not_mem_support_iff.mp hi
  change d i=0 at hz
  simp [hz]

include L in
theorem derivative_independent_prod (i : V) (S : Finset V) (d : V → ℕ)
    (h : i∉S) : D i (∏ j∈S,(MvPolynomial.X j : MvPolynomial V R)^(d j))=0 := by
  induction S using Finset.induction_on with
  | empty => simpa using L.c i 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,L.mul,derivative_pow D L,L.x]
    have hia : a≠i := fun hia => h (hia ▸ Finset.mem_insert_self a S)
    have hS : i∉S := fun hi => h (Finset.mem_insert_of_mem hi)
    rw [if_neg hia,ih hS]
    ring

include L in
/-- Euler derivative X_i∂_i of an actual product monomial is
exactly the i-th exponent times that monomial. This handles the
zero-exponent case without introducing a Laurent monomial. -/
theorem euler_productTerm (d : V → ℕ) (w : R) (i : V) :
    (MvPolynomial.X i : MvPolynomial V R)*D i (productTerm d w)=
      MvPolynomial.C (d i : R)*productTerm d w := by
  classical
  let H : MvPolynomial V R := MvPolynomial.C w*
    ∏ j∈Finset.univ.erase i,(MvPolynomial.X j : MvPolynomial V R)^(d j)
  have he : productTerm d w=(MvPolynomial.X i : MvPolynomial V R)^(d i)*H := by
    unfold productTerm H
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hH : D i H=0 := by
    unfold H
    rw [L.mul,L.c,derivative_independent_prod D L i _ d (Finset.not_mem_erase _ _)]
    ring
  rw [he,L.mul,derivative_pow D L,L.x,if_pos rfl,hH]
  cases h : d i with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ,MvPolynomial.C_add,MvPolynomial.C_1]
    have hc : (k : MvPolynomial V R)=MvPolynomial.C (k:R) := by simpa using (map_natCast (MvPolynomial.C : R →+* MvPolynomial V R) k).symm
    rw [hc]
    ring

/-- Multiplication by a coordinate power updates exactly one
actual exponent in the multivariate monomial. -/
theorem productTerm_shift (d : V → ℕ) (w : R) (i : V) (k : ℕ) :
    (MvPolynomial.X i : MvPolynomial V R)^k*productTerm d w=
      productTerm (Function.update d i (d i+k)) w := by
  classical
  unfold productTerm
  have he : (∏ j,(MvPolynomial.X j : MvPolynomial V R)^Function.update d i (d i+k) j)=
      MvPolynomial.X i^(d i+k)*∏ j∈Finset.univ.erase i,(MvPolynomial.X j : MvPolynomial V R)^(d j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),pow_add]
  ring

def rowPower (j : ℕ) (b : Bool) : ℕ := if b then j+1 else j
def rowScalar (M : R) (j a : ℕ) (b : Bool) : R :=
  if b then M+1-(j : R)-(a : R) else (j : R)+(a : R)

include L in
/-- Actual physical differential row action on arbitrary
multivariate product monomial. Output degree and coefficient are
exactly the shifted physical Eq9 row. -/
theorem rowOp_productTerm (M : R) (j : ℕ) (b : Bool) (i : V) (d : V → ℕ) (w : R) :
    shiftedRowOp D M j b i (productTerm d w)=
      productTerm (Function.update d i (d i+rowPower j b)) (rowScalar M j (d i) b*w) := by
  unfold shiftedRowOp
  rw [euler_productTerm D L]
  have hC (c : R) :
      MvPolynomial.C c*productTerm d w=productTerm d (c*w) := by
    unfold productTerm
    rw [map_mul,mul_assoc]
  cases b
  · simp only [Bool.false_eq_true,if_false,rowPower,rowScalar]
    rw [← add_mul,← map_add,hC,productTerm_shift]
  · simp only [if_pos rfl,if_true,rowPower,rowScalar]
    rw [← sub_mul,← map_sub,hC,productTerm_shift]

end FQHEResearch.JainRowMonomialAction
