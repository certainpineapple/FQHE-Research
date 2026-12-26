import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedCoefficientPolynomial {d : ℕ} (x : Fin d→ℂ) : ℂ[X] :=
  ∑ j : Fin d, (C (x j)*X^j.val)

theorem chargedCoefficientPolynomial_coeff {d : ℕ} (x : Fin d→ℂ) (i : Fin d) :
    (chargedCoefficientPolynomial x).coeff i.val=x i := by
  classical
  simp only [chargedCoefficientPolynomial, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    have hne' : i.val≠j.val := by intro he; exact hne (Fin.ext he.symm)
    simp [hne',Ne.symm hne']
  · simp

theorem chargedCoefficientPolynomial_degree {d : ℕ} (hd : 0<d) (x : Fin d→ℂ) :
    (chargedCoefficientPolynomial x).natDegree<d := by
  unfold chargedCoefficientPolynomial
  have h : (∑ j : Fin d,(C (x j)*X^j.val)).natDegree≤d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    calc
      (C (x j)*X^j.val).natDegree≤(X^j.val : ℂ[X]).natDegree := natDegree_C_mul_le _ _
      _=j.val := natDegree_X_pow _
      _≤d-1 := by have ht := j.isLt; omega
  omega

theorem chargedCoefficientPolynomial_reconstruct {d : ℕ} (p : ℂ[X])
    (hp : p.natDegree<d) :
    chargedCoefficientPolynomial (fun j : Fin d=>p.coeff j.val)=p := by
  ext n
  by_cases hn : n<d
  · exact chargedCoefficientPolynomial_coeff (fun j : Fin d=>p.coeff j.val) ⟨n,hn⟩
  · have hd : 0<d := by omega
    have h := chargedCoefficientPolynomial_degree hd (fun j : Fin d=>p.coeff j.val)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (chargedCoefficientPolynomial
      (fun j : Fin d=>p.coeff j.val)).natDegree<n),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<n)]

noncomputable def chargedMultiplyMatrix {a d : ℕ} (W : ℂ[X]) :
    Fin a→Fin d→ℂ :=
  fun i j => (W*X^j.val).coeff i.val

theorem chargedMultiplyMatrix_coeff {a d : ℕ} (W : ℂ[X]) (x : Fin d→ℂ)
    (i : Fin a) :
    ∑ j, (chargedMultiplyMatrix W i j*x j) =
      (W*chargedCoefficientPolynomial x).coeff i.val := by
  classical
  simp only [chargedMultiplyMatrix, chargedCoefficientPolynomial, Finset.mul_sum,
    finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show W*(C (x j)*X^j.val) = C (x j)*(W*X^j.val) by ring, coeff_C_mul]
  ring

/-- M is injective at exactly the degree capacity needed in L181. -/
theorem chargedMultiplyMatrix_injective {a d : ℕ} (W : ℂ[X]) (hW : W≠0)
    (hd : 0<d) (ha : W.natDegree+d≤a) :
    Function.Injective (fun x : Fin d→ℂ=>fun i : Fin a=>
      ∑ j,(chargedMultiplyMatrix W i j*x j)) := by
  intro x y hxy
  have hx := chargedCoefficientPolynomial_degree hd x
  have hy := chargedCoefficientPolynomial_degree hd y
  have hdx : (W*chargedCoefficientPolynomial x).natDegree<a :=
    lt_of_le_of_lt natDegree_mul_le (by omega)
  have hdy : (W*chargedCoefficientPolynomial y).natDegree<a :=
    lt_of_le_of_lt natDegree_mul_le (by omega)
  have he : W*chargedCoefficientPolynomial x=W*chargedCoefficientPolynomial y := by
    ext n
    by_cases hn : n<a
    · exact (chargedMultiplyMatrix_coeff W x ⟨n,hn⟩).symm.trans
        ((congrFun hxy ⟨n,hn⟩).trans (chargedMultiplyMatrix_coeff W y ⟨n,hn⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (W*chargedCoefficientPolynomial x).natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : (W*chargedCoefficientPolynomial y).natDegree<n)]
  have hp : chargedCoefficientPolynomial x=chargedCoefficientPolynomial y :=
    mul_left_cancel₀ hW he
  funext i
  rw [←chargedCoefficientPolynomial_coeff x i, hp, chargedCoefficientPolynomial_coeff y i]

end FQHEResearch
