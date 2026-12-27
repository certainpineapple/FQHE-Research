import FQHEResearch.ChargedRowCoordinates
import FQHEResearch.ChargedB01PhysicalMap

namespace FQHEResearch
open Polynomial

theorem chargedPowerRow_fg_bound (j : ℕ) (P κ c : ℂ)
    (A B F G : ℂ[X])
    (hκ : κ=P-c*((j+1:ℕ):ℂ)) (hκ0 : κ≠0)
    (hA : chargedCoeffBound (j+1) A)
    (hB : chargedCoeffBound (j+2) B)
    (hTop : A.coeff j = -P*B.coeff (j+1))
    (hF : C κ*F=A+C c*B.derivative)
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
    · have hj : Nat.le (j+1) i := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.le_of_succ_le_succ hi) (Ne.symm he))
      rw [hB (i+1) (by omega), hBoundF i hj, add_zero]

theorem chargedPowerRow_fg_inverse_bound (j : ℕ) (P κ c : ℂ)
    (F G : ℂ[X])
    (hκ : κ=P-c*((j+1:ℕ):ℂ))
    (hF : chargedCoeffBound (j+1) F)
    (hG : chargedCoeffBound (j+1) G) :
    let B := G-X*F
    let A := C κ*F-C c*B.derivative
    chargedCoeffBound (j+1) A ∧ chargedCoeffBound (j+2) B ∧
      A.coeff j= -P*B.coeff (j+1) := by
  let B := G-X*F
  let A := C κ*F-C c*B.derivative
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
κF=A+c B′ and G=B+XF, without a dimension argument. -/
theorem chargedPowerRow_fg_forward_inverse (A B : ℂ[X]) (κ c : ℂ) (hκ : κ≠0) :
    let F := C κ⁻¹*(A+C c*B.derivative)
    let G := B+X*F
    C κ*F=A+C c*B.derivative ∧
      G-X*F=B ∧ C κ*F-C c*(G-X*F).derivative=A := by
  let F := C κ⁻¹*(A+C c*B.derivative)
  let G := B+X*F
  have hF : C κ*F=A+C c*B.derivative := by
    dsimp [F]
    rw [←mul_assoc, ←C_mul, mul_inv_cancel₀ hκ, C_1, one_mul]
  have hB : G-X*F=B := by dsimp [G]; ring
  exact ⟨hF,hB,by rw [hF,hB]; ring⟩

/-- Starting with F,G, the inverse formulas and forward transform return F,G. -/
theorem chargedPowerRow_fg_inverse_forward (F G : ℂ[X]) (κ c : ℂ) (hκ : κ≠0) :
    let B := G-X*F
    let A := C κ*F-C c*B.derivative
    C κ⁻¹*(A+C c*B.derivative)=F ∧
      B+X*(C κ⁻¹*(A+C c*B.derivative))=G := by
  let B := G-X*F
  let A := C κ*F-C c*B.derivative
  have hA : A+C c*B.derivative=C κ*F := by dsimp [A]; ring
  have hF : C κ⁻¹*(A+C c*B.derivative)=F := by
    rw [hA, ←mul_assoc, ←C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
  exact ⟨hF,by rw [hF]; ring⟩

/-- New B01 input conventions (p=1 includes the bosonic branch). -/
def chargedPowerJastrowDegree (p s : ℕ) : ℕ := p*(s-1)
noncomputable def chargedPowerC (p : ℕ) : ℂ := ((p:ℂ)-1)/2
noncomputable def chargedPowerKappa (p a s : ℕ) : ℂ :=
    (chargedPowerJastrowDegree p s:ℂ)-chargedPowerC p*(a:ℂ)

theorem chargedPowerKappa_nonzero (p a s : ℕ) (hp : 1≤p) (ha : a+2≤s) :
    chargedPowerKappa p a s≠0 := by
  have hs : 1≤s := by omega
  have hP : (1:ℝ)≤(p:ℝ) := by exact_mod_cast hp
  have hA : (a:ℝ)+2≤(s:ℝ) := by exact_mod_cast ha
  have hM : (0:ℝ)≤(p:ℝ)*((s:ℝ)-1-(a:ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hR : (0:ℝ)<(p:ℝ)*((s:ℝ)-1)-((p:ℝ)-1)/2*(a:ℝ) := by
    have h1 : (1:ℝ)≤(p:ℝ)*((s:ℝ)-1-(a:ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) (show (0:ℝ)≤(s:ℝ)-2-(a:ℝ) by linarith)]
    have h2 : (0:ℝ)≤(p:ℝ)*(a:ℝ) := by positivity
    nlinarith
  intro h
  apply hR.ne'
  apply Complex.ofReal_injective
  unfold chargedPowerKappa chargedPowerC chargedPowerJastrowDegree at h
  rw [Nat.cast_mul,Nat.cast_sub hs] at h
  push_cast at h ⊢
  exact h

theorem chargedPowerC_two : chargedPowerC 2=1/2 := by norm_num [chargedPowerC]

theorem chargedPowerKappa_two (a s : ℕ) :
    chargedPowerKappa 2 a s=chargedB01Kappa a s := by
  unfold chargedPowerKappa chargedPowerJastrowDegree chargedB01Kappa
  rw [chargedPowerC_two]
  ring

end FQHEResearch
