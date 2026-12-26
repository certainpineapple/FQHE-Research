import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open Polynomial

def chargedCoeffBound (d : ℕ) (p : ℂ[X]) : Prop :=
  ∀ i : ℕ, d≤i → p.coeff i=0

theorem chargedRow_fg_bound (j : ℕ) (P κ : ℂ)
    (A B F G : ℂ[X])
    (hκ : κ=P-((j+1:ℕ):ℂ)/2) (hκ0 : κ≠0)
    (hA : chargedCoeffBound (j+1) A)
    (hB : chargedCoeffBound (j+2) B)
    (hTop : A.coeff j = -P*B.coeff (j+1))
    (hF : C κ*F=A+C (1/2)*B.derivative)
    (hG : G=B+X*F) :
    chargedCoeffBound (j+1) F ∧ chargedCoeffBound (j+1) G := by
  have hBoundF : chargedCoeffBound (j+1) F := by
    intro i hi
    have h := congrArg (fun p : ℂ[X]=>p.coeff i) hF
    simp only [coeff_C_mul, coeff_add, coeff_derivative] at h
    rw [hA i hi, hB (i+1) (by omega)] at h
    simp at h
    exact h.resolve_left hκ0
  refine ⟨hBoundF,?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    rw [hG, coeff_add, coeff_X_mul]
    by_cases he : i=j
    · subst i
      have h := congrArg (fun p : ℂ[X]=>p.coeff j) hF
      simp only [coeff_C_mul, coeff_add, coeff_derivative] at h
      rw [hTop] at h
      have hz : κ*(B.coeff (j+1)+F.coeff j)=0 := by
        rw [mul_add, h, hκ]
        simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
        ring
      exact (mul_eq_zero.mp hz).resolve_left hκ0
    · have hj : j+1≤i := by omega
      rw [hB (i+1) (by omega), hBoundF i hj, add_zero]

theorem chargedRow_fg_inverse_bound (j : ℕ) (P κ : ℂ)
    (F G : ℂ[X])
    (hκ : κ=P-((j+1:ℕ):ℂ)/2)
    (hF : chargedCoeffBound (j+1) F)
    (hG : chargedCoeffBound (j+1) G) :
    let B := G-X*F
    let A := C κ*F-C (1/2)*B.derivative
    chargedCoeffBound (j+1) A ∧ chargedCoeffBound (j+2) B ∧
      A.coeff j= -P*B.coeff (j+1) := by
  let B := G-X*F
  let A := C κ*F-C (1/2)*B.derivative
  have hBoundB : chargedCoeffBound (j+2) B := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [B, coeff_sub, coeff_X_mul]
      rw [hG (i+1) (by omega), hF i (by omega), sub_zero]
  have hBoundA : chargedCoeffBound (j+1) A := by
    intro i hi
    simp only [A, coeff_sub, coeff_C_mul, coeff_derivative]
    rw [hF i hi, hBoundB (i+1) (by omega)]
    simp
  refine ⟨hBoundA,hBoundB,?_⟩
  have hb : B.coeff (j+1) = -(F.coeff j) := by
    simp only [B, coeff_sub, coeff_X_mul]
    rw [hG (j+1) (by omega), zero_sub]
  simp only [A, coeff_sub, coeff_C_mul, coeff_derivative]
  have hb' : G.coeff (j+1) - (X*F).coeff (j+1) = -F.coeff j := by
    simpa only [B, coeff_sub] using hb
  rw [hb',hκ]
  simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Explicit forward and backward formulas resolve the equations
κF=A+B′/2 and G=B+XF, without a dimension argument. -/
theorem chargedRow_fg_forward_inverse (A B : ℂ[X]) (κ : ℂ) (hκ : κ≠0) :
    let F := C κ⁻¹*(A+C (1/2)*B.derivative)
    let G := B+X*F
    C κ*F=A+C (1/2)*B.derivative ∧
      G-X*F=B ∧ C κ*F-C (1/2)*(G-X*F).derivative=A := by
  let F := C κ⁻¹*(A+C (1/2)*B.derivative)
  let G := B+X*F
  have hF : C κ*F=A+C (1/2)*B.derivative := by
    dsimp [F]
    rw [←mul_assoc, ←C_mul, mul_inv_cancel₀ hκ, C_1, one_mul]
  have hB : G-X*F=B := by dsimp [G]; ring
  exact ⟨hF,hB,by rw [hF,hB]; ring⟩

/-- Starting with F,G, the inverse formulas and forward transform return F,G. -/
theorem chargedRow_fg_inverse_forward (F G : ℂ[X]) (κ : ℂ) (hκ : κ≠0) :
    let B := G-X*F
    let A := C κ*F-C (1/2)*B.derivative
    C κ⁻¹*(A+C (1/2)*B.derivative)=F ∧
      B+X*(C κ⁻¹*(A+C (1/2)*B.derivative))=G := by
  let B := G-X*F
  let A := C κ*F-C (1/2)*B.derivative
  have hA : A+C (1/2)*B.derivative=C κ*F := by dsimp [A]; ring
  have hF : C κ⁻¹*(A+C (1/2)*B.derivative)=F := by
    rw [hA, ←mul_assoc, ←C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  exact ⟨hF,by rw [hF]; ring⟩

end FQHEResearch
