import FQHEResearch.JainExternalRankCancellation
import FQHEResearch.FiniteMvPolynomialDomain

namespace FQHEResearch.JainLocalRankTransfer
open MvPolynomial
open FQHEResearch.JainExternalRankCancellation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Coefficient-wise exterior cancellation in the true nested
polynomial ring. Common six-variable directions U,V have real
coefficients; their scalar amplitudes A,B are exterior
polynomials. Multiplication by the common nonzero exterior
factor H cannot change their internal direction span. -/
theorem cancel_outer_polynomial (C₀ : ℝ→+*R) (H A B : R) (hH : H≠0)
    (U V : MvPolynomial (Fin 6) ℝ) (P : MvPolynomial (Fin 6) R)
    (h : MvPolynomial.C H*P=
      MvPolynomial.C A*MvPolynomial.map C₀ U+MvPolynomial.C B*MvPolynomial.map C₀ V) :
    ∃ A' B' : R,P=
      MvPolynomial.C A'*MvPolynomial.map C₀ U+MvPolynomial.C B'*MvPolynomial.map C₀ V := by
  have hc (d : Fin 6→₀ℕ) : H*MvPolynomial.coeff d P=
      C₀ (MvPolynomial.coeff d U)*A+C₀ (MvPolynomial.coeff d V)*B := by
    have hd := congrArg (MvPolynomial.coeff d) h
    simp only [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_map] at hd
    simpa [mul_comm] using hd
  obtain ⟨A',B',h'⟩ := cancel_rankAtMostTwo C₀ H A B hH
    (fun d=>MvPolynomial.coeff d U) (fun d=>MvPolynomial.coeff d V)
    (fun d=>MvPolynomial.coeff d P) hc
  refine ⟨A',B',?_⟩
  ext d
  simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  simpa [mul_comm] using h' d

/-- Inner multiplication cancellation with two actual divisible
directions. No rational function division in multiple variables
is introduced; exact divisibility U=D*U₀, V=D*V₀ is used. -/
theorem cancel_inner_polynomial (C₀ : ℝ→+*R) (hC : Function.Injective C₀)
    (D U V U₀ V₀ : MvPolynomial (Fin 6) ℝ) (hD : D≠0)
    (hU : U=D*U₀) (hV : V=D*V₀) (A B : R)
    (Q : MvPolynomial (Fin 6) R)
    (h : MvPolynomial.map C₀ D*Q=
      MvPolynomial.C A*MvPolynomial.map C₀ U+MvPolynomial.C B*MvPolynomial.map C₀ V) :
    Q=MvPolynomial.C A*MvPolynomial.map C₀ U₀+MvPolynomial.C B*MvPolynomial.map C₀ V₀ := by
  letI : NoZeroDivisors (MvPolynomial (Fin 6) R) :=
    FQHEResearch.finiteMvPolynomial_noZeroDivisors R 6
  letI : IsDomain (MvPolynomial (Fin 6) R) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  have hd : MvPolynomial.map C₀ D≠0 := by
    intro hz
    apply hD
    apply MvPolynomial.map_injective C₀ hC
    simpa using hz
  apply mul_left_cancel₀ hd
  rw [h,hU,hV,map_mul,map_mul]
  ring

/-- Complete algebraic transfer of any two true divisible local
directions through the common-factor quotient and arbitrary
new inner multiplier. This lemma retains the SAME U₀,V₀
directions for every exterior ring, spectator and target p. -/
theorem arbitrary_inner_remultiply (C₀ : ℝ→+*R) (hC : Function.Injective C₀)
    (H A B : R) (hH : H≠0)
    (D D' U V U₀ V₀ : MvPolynomial (Fin 6) ℝ) (hD : D≠0)
    (hU : U=D*U₀) (hV : V=D*V₀) (Q : MvPolynomial (Fin 6) R)
    (h : MvPolynomial.C H*(MvPolynomial.map C₀ D*Q)=
      MvPolynomial.C A*MvPolynomial.map C₀ U+MvPolynomial.C B*MvPolynomial.map C₀ V) :
    ∃ A' B' : R,MvPolynomial.map C₀ D'*Q=
      MvPolynomial.C A'*MvPolynomial.map C₀ (D'*U₀)+
        MvPolynomial.C B'*MvPolynomial.map C₀ (D'*V₀) := by
  obtain ⟨A',B',h'⟩ := cancel_outer_polynomial C₀ H A B hH U V _ h
  have hQ := cancel_inner_polynomial C₀ hC D U V U₀ V₀ hD hU hV A' B' Q h'
  refine ⟨A',B',?_⟩
  rw [hQ,map_mul,map_mul]
  ring

end FQHEResearch.JainLocalRankTransfer
