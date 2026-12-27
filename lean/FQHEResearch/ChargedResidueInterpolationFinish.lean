import FQHEResearch.ChargedResidueDegree
import FQHEResearch.FiniteMvPolynomialDomain

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedResidue_headB_relation {n : ℕ} (r : ℕ) (S : Finset ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hdeg : chargedResidueBound r R) (hcard : r+2≤S.card)
    (hB : ∀ w∈S,∀ ε,chargedResidueHeadB R w ε=0) :
    ∀ ε : Fin n→Fin 2, R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε) := by
  intro ε
  let P0 := MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 0 ε))
  let P1 := MvPolynomial.finSuccEquiv ℂ n (R (Fin.cons 1 ε))
  have hdegB : (P1-X*P0).natDegree<S.card := by
    have h := chargedResidue_headB_degree r R hdeg ε
    change (P1-X*P0).natDegree≤r+1 at h
    omega
  have hz : P1-X*P0=0 := by
    apply chargedSymbolicPolynomial_zero_of_center_roots _ S hdegB
    intro w hw
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,P0,P1,
      ←chargedResidueHeadSpecialize_eval_split]
    exact hB w hw ε
  apply (MvPolynomial.finSuccEquiv ℂ n).injective
  rw [map_mul,MvPolynomial.finSuccEquiv_X_zero]
  exact sub_eq_zero.mp hz

theorem chargedResidue_headF_finish {n : ℕ} (S : Finset ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hrel : ∀ ε : Fin n→Fin 2, R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε))
    (hF : ∀ w∉S,∀ ε,chargedResidueHeadF R w ε=0) :
    R=0 := by
  have hf (ε : Fin n→Fin 2) : R (Fin.cons 0 ε)=0 := by
    apply (MvPolynomial.finSuccEquiv ℂ n).injective
    rw [map_zero]
    apply chargedSymbolicPolynomial_zero_off_finite _ S
    intro w hw
    rw [←chargedResidueHeadSpecialize_eval_split]
    exact hF w hw ε
  have hg (ε : Fin n→Fin 2) : R (Fin.cons 1 ε)=0 := by rw [hrel,hf,mul_zero]
  funext ε
  change R ε=0
  rw [←Fin.cons_self_tail ε]
  have he : ε 0=0 ∨ ε 0=1 := by omega
  rcases he with h|h
  · rw [h]
    exact hf _
  · rw [h]
    exact hg _

theorem chargedMv_X_sub_C_ne_zero {n : ℕ} (i : Fin n) (w : ℂ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)-MvPolynomial.C w≠0 := by
  classical
  intro h
  have he : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)=MvPolynomial.C w :=
    sub_eq_zero.mp h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) he
  simp [MvPolynomial.coeff_X,MvPolynomial.coeff_C] at hc
  have hn : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro hh
    have hh' := congrArg (fun d : Fin n →₀ ℕ=>d i) hh
    simp at hh'
  simp [hn] at hc

theorem chargedResidue_cross_ne_zero (n : ℕ) (w : ℂ) (e : ℕ) :
    (∏ i : Fin n, ((MvPolynomial.X i : MvPolynomial (Fin n) ℂ)-MvPolynomial.C w)^e)≠0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin n) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ n
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero e (chargedMv_X_sub_C_ne_zero i w)

end FQHEResearch
