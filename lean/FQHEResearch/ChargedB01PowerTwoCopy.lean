import FQHEResearch.ChargedB01PowerProjectionW
import FQHEResearch.ChargedB01PowerResidueLocal
import FQHEResearch.ChargedTwoCopyResidue

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerResidueLocalRow {n : ℕ} (κ c : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ) :
    MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ :=
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let H' : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := H
  let Wx := chargedLiftRow x W
  let Nx := chargedLiftRow x N
  if b=0 then
    MvPolynomial.C κ*Wx*H'+
      chargedPowerClearedMixed c x y Wx Nx (-(MvPolynomial.X x)*H')
  else chargedPowerClearedMixed c x y Wx Nx H'

noncomputable def chargedPowerResidueRows {n : ℕ} (κ c : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ→
      MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ
  | [],H=>H
  | i::l,H=>chargedPowerResidueLocalRow κ c W N i (ε i)
      (chargedPowerResidueRows κ c W N ε l H)

/-- First copy is the alternating component Δ R; second copy is
the original Δ^p. Coordinate derivatives act before identifying copies. -/
noncomputable def chargedPowerResidueInput {n : ℕ} (power : ℕ) (R : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (chargedDoubleDim n)) ℂ :=
  MvPolynomial.rename (fun i=>chargedDoubleSlot n i 0)
    ((chargedVandermonde : MvPolynomial (Fin n) ℂ)*R) *
  (MvPolynomial.rename (fun i=>chargedDoubleSlot n i 1)
    (chargedVandermonde : MvPolynomial (Fin n) ℂ))^power

noncomputable def chargedPowerClearedResidueProjection {n : ℕ}
    (power : ℕ) (κ c : ℂ) (W N : ℂ[X])
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ ε : Fin (n+1)→Fin 2,
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows κ c W N ε (List.finRange (n+1)) (chargedPowerResidueInput power (R ε)))

theorem chargedPowerResidueRows_append {n : ℕ} (κ c : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l s : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ) :
    chargedPowerResidueRows κ c W N ε (l++s) H=
      chargedPowerResidueRows κ c W N ε l (chargedPowerResidueRows κ c W N ε s H) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,chargedPowerResidueRows,ih]

/-- At the old parameter p=2 and c=1/2 these definitions are
literally the previously checked residue model. -/
theorem chargedPowerResidueLocalRow_two {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2) (H : MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ) :
    chargedPowerResidueLocalRow κ (1/2) W N i b H=chargedResidueLocalRow κ W N i b H := by
  rfl

theorem chargedPowerResidueInput_two {n : ℕ} (H : MvPolynomial (Fin n) ℂ) :
    chargedPowerResidueInput 2 H=chargedResidueInput H := by rfl

end FQHEResearch
