import FQHEResearch.ChargedResidueLocalShift
import FQHEResearch.ChargedDeltaFactor
import Mathlib.Data.List.FinRange

namespace FQHEResearch
open Polynomial
open scoped BigOperators

def chargedDoubleDim : ℕ→ℕ
  | 0=>0
  | n+1=>chargedDoubleDim n+2

def chargedDoubleSlot : (n : ℕ) → Fin n → Fin 2 → Fin (chargedDoubleDim n)
  | 0,i,_=>Fin.elim0 i
  | n+1,i,b=>Fin.cases (if b=0 then (0 : Fin (chargedDoubleDim n+1+1)) else (0 : Fin (chargedDoubleDim n+1)).succ)
      (fun j=>(chargedDoubleSlot n j b).succ.succ) i

def chargedDoubleDiag : (n : ℕ) → Fin (chargedDoubleDim n) → Fin n
  | 0,i=>Fin.elim0 i
  | n+1,i=>Fin.cases 0 (fun j=>Fin.cases 0
      (fun k=>(chargedDoubleDiag n k).succ) j) i

theorem chargedDoubleDiag_slot (n : ℕ) (i : Fin n) (b : Fin 2) :
    chargedDoubleDiag n (chargedDoubleSlot n i b)=i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · by_cases h : b=0
      · simp [chargedDoubleSlot,chargedDoubleDiag,h]
      · simp only [chargedDoubleSlot,chargedDoubleDiag,Fin.cases_zero,Fin.cases_succ,if_neg h]
    · intro i
      simp [chargedDoubleSlot,chargedDoubleDiag,ih]

noncomputable def chargedResidueLocalRow {n : ℕ} (κ : ℂ) (W N : ℂ[X])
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
      chargedClearedMixed x y Wx Nx (-(MvPolynomial.X x)*H')
  else chargedClearedMixed x y Wx Nx H'

noncomputable def chargedResidueRows {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ→
      MvPolynomial (Fin (chargedDoubleDim (n+1))) ℂ
  | [],H=>H
  | i::l,H=>chargedResidueLocalRow κ W N i (ε i) (chargedResidueRows κ W N ε l H)

noncomputable def chargedResidueInput {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (chargedDoubleDim n)) ℂ :=
  MvPolynomial.rename (fun i=>chargedDoubleSlot n i 0)
    ((chargedVandermonde : MvPolynomial (Fin n) ℂ)*p) *
  (MvPolynomial.rename (fun i=>chargedDoubleSlot n i 1)
    (chargedVandermonde : MvPolynomial (Fin n) ℂ))^2

/-- Original Eq202, cleared denominator W in each slot; output is before
division by Δ_q³. Each component input R is an actual polynomial. -/
noncomputable def chargedClearedResidueProjection {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial (Fin (n+1)) ℂ :=
  ∑ ε : Fin (n+1)→Fin 2,
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedResidueRows κ W N ε (List.finRange (n+1)) (chargedResidueInput (R ε)))

/-- B contraction of first variable, at scalar w, using the exact head
specialization on component polynomial (not physical pair H). -/
noncomputable def chargedResidueHeadSpecialize (n : ℕ) (w : ℂ) :
    MvPolynomial (Fin (n+1)) ℂ→+*MvPolynomial (Fin n) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C w) MvPolynomial.X)

noncomputable def chargedResidueHeadF {n : ℕ} (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (w : ℂ) : (Fin n→Fin 2)→MvPolynomial (Fin n) ℂ :=
  fun ε=>chargedResidueHeadSpecialize n w (R (Fin.cons 0 ε))

noncomputable def chargedResidueHeadB {n : ℕ} (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (w : ℂ) : (Fin n→Fin 2)→MvPolynomial (Fin n) ℂ :=
  fun ε=>chargedResidueHeadSpecialize n w (R (Fin.cons 1 ε))-
      MvPolynomial.C w*chargedResidueHeadF R w ε

end FQHEResearch
