import FQHEResearch.ChargedRowOperatorCommutation

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedLiftRow_mul {q : ℕ} (i : Fin (q+1)) (p r : ℂ[X]) :
    chargedLiftRow i (p*r)=chargedLiftRow i p*chargedLiftRow i r := by
  simp [chargedLiftRow,Polynomial.eval₂_mul]

theorem chargedLiftRow_sub {q : ℕ} (i : Fin (q+1)) (p r : ℂ[X]) :
    chargedLiftRow i (p-r)=chargedLiftRow i p-chargedLiftRow i r := by
  simp [chargedLiftRow,Polynomial.eval₂_sub]

theorem chargedLiftRow_add {q : ℕ} (i : Fin (q+1)) (p r : ℂ[X]) :
    chargedLiftRow i (p+r)=chargedLiftRow i p+chargedLiftRow i r := by
  simp [chargedLiftRow,Polynomial.eval₂_add]

theorem chargedLiftRow_C {q : ℕ} (i : Fin (q+1)) (c : ℂ) :
    chargedLiftRow i (C c)=MvPolynomial.C c := by
  simp [chargedLiftRow]

theorem chargedPartial_pow_four {q : ℕ} (i : Fin (q+1))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (p^4)=4*p^3*chargedPartial i p := by
  have hp4 : p^4=(p*p)*(p*p) := by ring
  have hp3 : p^3=(p*p)*p := by ring
  rw [hp4,hp3]
  simp only [chargedPartial_mul]
  ring

noncomputable def chargedClearedPhysicalRow {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (W N F G : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    MvPolynomial (Fin (q+1)) ℂ :=
  let B := chargedPhysicalRowB F G
  chargedLiftRow i W*(MvPolynomial.C κ*chargedLiftRow i F-
      MvPolynomial.C (1/2 : ℂ)*chargedLiftRow i B.derivative)*H +
    chargedLiftRow i W*chargedLiftRow i B*chargedPartial i H+
      chargedLiftRow i N*chargedLiftRow i B*H

theorem chargedPhysicalRowB_mul {κ : ℂ} (W F G : ℂ[X]) :
    chargedPhysicalRowB (W*F) (W*G)=W*chargedPhysicalRowB F G := by
  simp only [chargedPhysicalRowB]
  ring

theorem chargedPhysicalRowA_mul (κ : ℂ) (W F G : ℂ[X]) :
    chargedPhysicalRowA κ (W*F) (W*G)=
      C κ*W*F-C (1/2)*(W*chargedPhysicalRowB F G).derivative := by
  have hb : W*G-X*(W*F)=W*(G-X*F) := by ring
  simp only [chargedPhysicalRowA,chargedPhysicalRowB,hb]
  ring

/-- Eq14 exact polynomial form: after clearing W, coefficient 7/2. -/
theorem chargedRowAt_W_quotient {q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (W F G : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i (chargedPhysicalRowA κ (W*F) (W*G))
      (chargedPhysicalRowB (W*F) (W*G)) ((chargedLiftRow i W)^4*H) =
      (chargedLiftRow i W)^4 *
        chargedClearedPhysicalRow κ i W (C (7/2)*W.derivative) F G H := by
  rw [chargedPhysicalRowA_mul,chargedPhysicalRowB_mul (κ:=κ)]
  simp only [chargedRowAt,chargedClearedPhysicalRow,Polynomial.derivative_mul,
    chargedLiftRow_add,chargedLiftRow_sub,chargedLiftRow_mul,chargedLiftRow_C,
    chargedPartial_mul,chargedPartial_pow_four,chargedPartial_lift_same]
  have hc : (MvPolynomial.C (7/2 : ℂ) : MvPolynomial (Fin (q+1)) ℂ) =
      4-MvPolynomial.C (1/2 : ℂ) := by
    calc
      _=MvPolynomial.C (4-(1/2 : ℂ)) := by congr 1 <;> norm_num
      _=_ := by rw [map_sub,map_ofNat]
  rw [hc]
  ring

end FQHEResearch
