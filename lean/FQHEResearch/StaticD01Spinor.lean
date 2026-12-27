import FQHEResearch.StaticD01Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! Homogeneous spinor coordinates and the two independent formal displacements. -/

namespace FQHEResearch.StaticD01
open Polynomial
noncomputable section

variable {n : ℕ}

/-- The chart u = √(1−x), v = √x exp(iφ), φ = 2πt. -/
def u (i : Fin n) : SphereField n :=
  ⟨fun z => (Real.sqrt (1 - (z i).1.val) : ℂ), by fun_prop⟩

def v (i : Fin n) : SphereField n :=
  ⟨fun z => (Real.sqrt (z i).1.val : ℂ) *
    Complex.exp (((2 * Real.pi * (z i).2.val : ℝ) : ℂ) * Complex.I), by fun_prop⟩

theorem spinor_unit (i : Fin n) :
    u i * star (u i) + v i * star (v i) = 1 := by
  ext z
  let r : ℂ := ((2 * Real.pi * (z i).2.val : ℝ) : ℂ) * Complex.I
  change (Real.sqrt (1 - (z i).1.val) : ℂ) * star (Real.sqrt (1 - (z i).1.val) : ℂ) +
    ((Real.sqrt (z i).1.val : ℂ) * Complex.exp r) *
    star ((Real.sqrt (z i).1.val : ℂ) * Complex.exp r) = 1
  have he : Complex.exp r * star (Complex.exp r) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [r, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, add_neg_cancel,
      Complex.exp_zero]
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr (z i).1.prop.2)
  have h₂ := Real.sq_sqrt (z i).1.prop.1
  rw [star_mul, mul_assoc, ← mul_assoc (Complex.exp r), he, one_mul]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← pow_two, ← Complex.ofReal_pow, h₁, h₂, sub_add_cancel, Complex.ofReal_one]

abbrev Pair (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

abbrev Order (p : ℕ) := {d : Fin p × Fin p // d.1.val + d.2.val < p}

abbrev Channel (n p : ℕ) := Pair n × Order p

/-- Outer variable ξ, inner variable ξ̄. -/
abbrev Series (R : Type*) [CommRing R] := Polynomial (Polynomial R)

abbrev Jet (n : ℕ) := Series (SphereField n)

def displace (i j k : Fin n) (M : ℕ) (a b : Fin n → SphereField n)
    (anti : Bool) : Jet n :=
  let c : SphereField n := ContinuousMap.const _ ((Real.sqrt M : ℂ)⁻¹)
  let t : Jet n := if anti then C X else X
  let base : Fin n → Jet n := fun l => C (C (a l))
  let step : Jet n := C (C (c * b i)) * t
  if k = i then base i - step else if k = j then base i + step else base k

/-- The orthogonal frame is e⊥ = (−v̄, ū). -/
def shifted (e : Pair n) (M : ℕ) (a b : Fin n → SphereField n)
    (anti : Bool) (k : Fin n) : Jet n :=
  displace e.val.1 e.val.2 k M a b anti

def jetU (e : Pair n) (M : ℕ) := shifted e M u (fun i => -star (v i)) false

def jetV (e : Pair n) (M : ℕ) := shifted e M v (fun i => star (u i)) false

def jetBarU (e : Pair n) (M : ℕ) := shifted e M (fun i => star (u i)) (-v) true

def jetBarV (e : Pair n) (M : ℕ) := shifted e M (fun i => star (v i)) u true

end
end FQHEResearch.StaticD01
