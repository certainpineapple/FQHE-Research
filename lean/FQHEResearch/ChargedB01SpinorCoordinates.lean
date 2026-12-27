import FQHEResearch.ChargedB01SphereRow
import FQHEResearch.ChargedOriginalRowSpaceBridge

namespace FQHEResearch
open Polynomial

/-- Algebraic row coefficient space of two single-conjugate spinor
polynomials, each degree at most m+1. This is not yet the physical
spectral statement identifying precisely the two lowest monopole shells. -/
def chargedB01SpinorBounds (m : ℕ) (f g : ℂ[X]) : Prop :=
  chargedCoeffBound (m+2) f ∧ chargedCoeffBound (m+2) g

/-- Exact forward map into Eq. (5), including the cancellation of the
top-degree A,B coefficients. -/
theorem chargedB01SpinorRow_mem (m : ℕ) (P : ℂ) (f g : ℂ[X])
    (h : chargedB01SpinorBounds m f g) :
    (chargedB01SpinorA P (m:ℂ) f g, chargedB01SpinorB f g)∈
      chargedOriginalRowSpace m P := by
  obtain ⟨hf,hg⟩ := h
  change chargedCoeffBound (m+2) (chargedB01SpinorA P (m:ℂ) f g) ∧
    chargedCoeffBound (m+3) (chargedB01SpinorB f g) ∧
    (chargedB01SpinorA P (m:ℂ) f g).coeff (m+1) =
      -P*(chargedB01SpinorB f g).coeff (m+2)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [chargedB01SpinorA,chargedB01AffineU,coeff_add,coeff_sub,
        coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.add_sub_cancel]
      rw [hf (i+1) hi,hg (i+1+1) (by omega)]
      simp
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [chargedB01SpinorB,coeff_sub,coeff_X_mul]
      rw [hg (i+1) (by omega),hf i (by omega)]
      ring
  · simp only [chargedB01SpinorA,chargedB01AffineU,chargedB01SpinorB,
      coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.add_sub_cancel]
    simp only [hg (m+2) (by omega), hg (m+1+1) (by omega), zero_mul, mul_zero, add_zero, zero_sub]
    push_cast
    <;> ring

/-- The inverse is explicit, with its physical denominator P+m+2. -/
noncomputable def chargedB01SpinorF (P m : ℂ) (A B : ℂ[X]) : ℂ[X] :=
  C (P+m+2)⁻¹*(A-B.derivative)

noncomputable def chargedB01SpinorG (P m : ℂ) (A B : ℂ[X]) : ℂ[X] :=
  B+X*chargedB01SpinorF P m A B

theorem chargedB01Spinor_inverse_A (P m : ℂ) (A B : ℂ[X]) (hd : P+m+2≠0) :
    chargedB01SpinorA P m (chargedB01SpinorF P m A B)
      (chargedB01SpinorG P m A B)=A := by
  simp only [chargedB01SpinorA,chargedB01AffineU,chargedB01SpinorG,
    derivative_add,derivative_mul,derivative_X,map_mul,map_one,one_mul]
  unfold chargedB01SpinorF
  -- The terms in X*F' cancel; combine the remaining scalar multiples.
  have hc : (C (P+m+1)*C ((P+m+2)⁻¹)+C ((P+m+2)⁻¹) : ℂ[X])=1 := by
    rw [← C_mul,← C_add]
    have hc' : (P+m+1)*(P+m+2)⁻¹+(P+m+2)⁻¹=1 := by
      field_simp [hd] <;> ring
    rw [hc']; simp
  calc
    _ = (C (P+m+1)*C ((P+m+2)⁻¹)+C ((P+m+2)⁻¹))*(A-B.derivative)+B.derivative := by
      ring
    _ = A := by rw [hc,one_mul]; ring

theorem chargedB01Spinor_inverse_B (P m : ℂ) (A B : ℂ[X]) :
    chargedB01SpinorB (chargedB01SpinorF P m A B)
      (chargedB01SpinorG P m A B)=B := by
  unfold chargedB01SpinorB chargedB01SpinorG
  ring

end FQHEResearch
