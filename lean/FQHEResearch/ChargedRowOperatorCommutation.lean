import FQHEResearch.ChargedSymbolicPairExtraction
import FQHEResearch.ChargedPhysicalRows

namespace FQHEResearch
open MvPolynomial

theorem chargedPartial_commute {q : ℕ} (i j : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (chargedPartial j p)=chargedPartial j (chargedPartial i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h0 (k : Fin (q+1)) : chargedPartial k (0 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
      simpa using chargedPartial_C k 0
    simp [chargedPartial_C,h0]
  | add p r hp hr => simp [chargedPartial_add,hp,hr]
  | mul_X p k hp =>
    by_cases hij : i=j
    · subst j
      rfl
    · have h0 (l : Fin (q+1)) : chargedPartial l (0 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
        simpa using chargedPartial_C l 0
      have h1 (l : Fin (q+1)) : chargedPartial l (1 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
        simpa using chargedPartial_C l 1
      simp only [chargedPartial_mul,chargedPartial_add,chargedPartial_X]
      by_cases hi : k=i <;> by_cases hj : k=j <;>
        simp [hi,hj,hij,Ne.symm hij,h0,h1,hp] <;> ring

theorem chargedRowAt_commute {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (A₁ B₁ A₂ B₂ : Polynomial ℂ) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ p)=
      chargedRowAt j A₂ B₂ (chargedRowAt i A₁ B₁ p) := by
  rw [chargedRowAt_pair_expand i j hne,chargedRowAt_pair_expand j i (Ne.symm hne),
    chargedPartial_commute i j p]
  ring

theorem chargedRowAt_mul_independent {q : ℕ} (i : Fin (q+1))
    (A B : Polynomial ℂ) (H F : MvPolynomial (Fin (q+1)) ℂ)
    (hH : chargedPartial i H=0) :
    chargedRowAt i A B (H*F)=H*chargedRowAt i A B F := by
  simp only [chargedRowAt,chargedPartial_mul,hH,zero_mul,zero_add]
  ring

theorem chargedRowAt_lift {q : ℕ} (i : Fin (q+1))
    (κ : ℂ) (F G p : Polynomial ℂ) :
    chargedRowAt i (chargedPhysicalRowA κ F G) (chargedPhysicalRowB F G)
      (chargedLiftRow i p)=chargedLiftRow i (chargedPhysicalRowAction κ F G p) := by
  rw [chargedRowAt,chargedPartial_lift_same,chargedPhysicalRowAction]
  simp only [chargedLiftRow,Polynomial.eval₂_add,Polynomial.eval₂_mul]

theorem chargedRowAt_lift_f_monomial {q : ℕ} (i : Fin (q+1)) (κ : ℂ) (j k : ℕ) :
    chargedRowAt i (chargedPhysicalRowA κ (Polynomial.X^j) 0)
      (chargedPhysicalRowB (Polynomial.X^j) 0) (chargedLiftRow i (Polynomial.X^k)) =
      MvPolynomial.C (κ+((j+1:ℕ):ℂ)/2-(k:ℂ))*(MvPolynomial.X i)^(j+k) := by
  rw [chargedRowAt_lift,chargedPhysicalRow_f_monomial]
  simp [chargedLiftRow]

theorem chargedRowAt_lift_g_monomial {q : ℕ} (i : Fin (q+1)) (κ : ℂ) (j k : ℕ) :
    chargedRowAt i (chargedPhysicalRowA κ 0 (Polynomial.X^j))
      (chargedPhysicalRowB 0 (Polynomial.X^j)) (chargedLiftRow i (Polynomial.X^k)) =
      MvPolynomial.C ((k:ℂ)-(j:ℂ)/2)*(MvPolynomial.X i)^(j+k-1) := by
  rw [chargedRowAt_lift,chargedPhysicalRow_g_monomial]
  simp [chargedLiftRow]

end FQHEResearch
