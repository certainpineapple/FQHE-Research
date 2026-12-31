import FQHEResearch.StaticD05Relative
import FQHEResearch.StaticD01PlaneMinimum
import FQHEResearch.StaticD03Min
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The labelled planar form (D.2) in relative guiding polynomials.
The spectator cyclotron patterns are orthogonal. We use the product
uniform measure of D01 for the polar variables t and φ/(2π). -/

namespace FQHEResearch.StaticD05
open StaticD01 StaticD03.Plane MeasureTheory MvPolynomial
noncomputable section

variable {n p : ℕ} (i j : Fin n)

def point (z : Fin n → ℂ) (k : Fin n) : Series ℂ :=
  if k = i then StaticD01.Plane.c (z i) - Polynomial.X
  else if k = j then StaticD01.Plane.c (z i) + Polynomial.X
  else StaticD01.Plane.c (z k)

def atPair (z : Fin n → ℂ) : P n →+* Series ℂ :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) (point i j z)

def setPair (s : Pattern n) (a b : Bool) : Pattern n :=
  Function.update (Function.update s i a) j b

/-- Coefficients of 1, z̄ᵢ, z̄ⱼ, z̄ᵢ z̄ⱼ after applying the two
cyclotron creation operators z̄−∂. -/
def regular (F : Wave n) (s : Pattern n) :=
  F (setPair i j s false false) - pderiv i (F (setPair i j s true false)) -
  pderiv j (F (setPair i j s false true)) +
  pderiv i (pderiv j (F (setPair i j s true true)))

def leftBar (F : Wave n) (s : Pattern n) :=
  F (setPair i j s true false) - pderiv j (F (setPair i j s true true))

def rightBar (F : Wave n) (s : Pattern n) :=
  F (setPair i j s false true) - pderiv i (F (setPair i j s true true))

def series (F : Wave n) (s : Pattern n) (z : Fin n → ℂ) :=
  let A := StaticD01.Plane.c (star (z i)) - Polynomial.C Polynomial.X
  let B := StaticD01.Plane.c (star (z i)) + Polynomial.C Polynomial.X
  atPair i j z (regular i j F s) + A * atPair i j z (leftBar i j F s) +
    B * atPair i j z (rightBar i j F s) + A * B * atPair i j z (F (setPair i j s true true))

/-- The extra j sample integrates out. At the pair center t = exp(−2|w|²)
and at every spectator t = exp(−|z|²). -/
def gaussian (i : Fin n) (u : Sample n) (k : Fin n) : ℂ :=
  (Real.sqrt (-Real.log (u k).1.val / (if k = i then 2 else 1)) : ℂ) *
    StaticD01.Plane.angle (u k)

/-- Extension by zero on the other exchange parity, as in (D.14). -/
def contact (p : ℕ) (F : Wave n) : ℝ :=
  (planeWeight p / 2) * ∑ s : Pattern n, ∑ o : Order p,
    if s i = false ∧ s j = false ∧ (o.val.1.val + o.val.2.val + 1) % 2 = p % 2 then
      ∫ u, ‖StaticD01.Plane.coeffAt o (series i j F s (gaussian i u))‖ ^ 2 ∂sphere n
    else 0

theorem contact_nonneg (F : Wave n) : 0 ≤ contact i j p F := by
  apply mul_nonneg (div_nonneg (planeWeight_pos _).le (by norm_num))
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun o _ => ?_
  split_ifs
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact le_rfl

/-- Static constrained energy in a fixed center-free block. -/
def onePair (p M : ℕ) (x : P n) := StaticD03.minimum (contact i j p) (Lifts M x)

end
end FQHEResearch.StaticD05
