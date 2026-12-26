import FQHEResearch.ChargedPairJets

namespace FQHEResearch
open Polynomial MvPolynomial

noncomputable def chargedLiftRow {q : ℕ} (i : Fin (q+1)) (p : ℂ[X]) :
    MvPolynomial (Fin (q+1)) ℂ :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem chargedPartial_lift_other {q : ℕ} (i j : Fin (q+1)) (hne : j≠i)
    (p : ℂ[X]) :
    chargedPartial i (chargedLiftRow j p)=0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,chargedPartial_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,chargedPartial_mul,chargedPartial_C,
      chargedPartial_Xpow,hne]

theorem chargedPartial_lift_same {q : ℕ} (i : Fin (q+1)) (p : ℂ[X]) :
    chargedPartial i (chargedLiftRow i p)=chargedLiftRow i p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,chargedPartial_add,Polynomial.derivative_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.derivative_monomial,
      chargedPartial_mul,chargedPartial_C,chargedPartial_Xpow,map_mul]
    <;> ring

theorem chargedLiftRow_rename {q : ℕ} (i j k : Fin (q+1)) (p : ℂ[X]) :
    MvPolynomial.rename (chargedCollapse i j) (chargedLiftRow k p) =
      chargedLiftRow (chargedCollapse i j k) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [chargedLiftRow] at hp hr
    simp [chargedLiftRow,Polynomial.eval₂_add,hp,hr]
  | monomial n c =>
    simp [chargedLiftRow,Polynomial.eval₂_monomial]

noncomputable def chargedRowAt {q : ℕ} (i : Fin (q+1)) (A B : ℂ[X])
    (p : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  chargedLiftRow i A*p+chargedLiftRow i B*chargedPartial i p

theorem chargedRowAt_add {q : ℕ} (i : Fin (q+1)) (A B : ℂ[X])
    (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i A B (p+r)=chargedRowAt i A B p+chargedRowAt i A B r := by
  simp only [chargedRowAt,chargedPartial_add]
  ring

end FQHEResearch
