import FQHEResearch.StaticD05LinearJet

/-! Separate the first antiholomorphic relative jet in the contact series. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable (e : Fin 6) (s : Pattern 4) (F : Wave 4) (u : Sample 4)

def displaced := series (ends e).1 (ends e).2 F s (gaussian (ends e).1 u)

theorem displaced_eq :
    let w := star (gaussian (ends e).1 u (ends e).1)
    let c := StaticD01.Plane.c w
    let y : Series ℂ := Polynomial.C Polynomial.X
    displaced e s F u =
      shiftPair e u (regular (ends e).1 (ends e).2 F s) +
      c * shiftPair e u (plusBars e s F - common e (twoBars e s F)) +
      (c*c - y*y) * shiftPair e u (twoBars e s F) +
      y * shiftPair e u (anti e s F) := by
  rw [← center_linear,← center_anti]
  simp only [displaced,series,map_add,map_sub,shiftPair,twoBars,get,LinearMap.proj_apply]
  ring

def view (e : Fin 6) (u : Sample 4) := (atSample u).comp (chart e)

theorem view_scale (f : P 4) (c : ℂ) : view e u (c • f) = c * view e u f := by
  simp [view,chart,atSample,← C_mul']

theorem displaced_coeff {p : ℕ} (hp : p = 1 ∨ p = 2) :
    let w := Polynomial.C (star (gaussian (ends e).1 u (ends e).1))
    let V := fun f => Polynomial.C (view e u (derive p e f))
    (displaced e s F u).coeff (p-1) =
      V (regular (ends e).1 (ends e).2 F s) +
        w * V (plusBars e s F - common e (twoBars e s F)) +
        (w*w - Polynomial.X*Polynomial.X) * V (twoBars e s F) +
        Polynomial.X * V (anti e s F) := by
  rw [displaced_eq]
  simp only [StaticD01.Plane.c,← map_mul (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    ← map_sub (Polynomial.C : Polynomial ℂ →+* Series ℂ),Polynomial.coeff_add,
    Polynomial.coeff_C_mul,shift_jet e u hp]
  rfl

theorem displaced_bar :
    ((displaced e s F u).coeff 0).coeff 1 = view e u (anti e s F) := by
  have h := displaced_coeff e s F u (p := 1) (Or.inl rfl)
  change ((displaced e s F u).coeff (1-1)).coeff 1 = _
  rw [h]
  simp [Polynomial.mul_coeff_one,derive]

theorem displaced_hol {p : ℕ} (hp : p = 1 ∨ p = 2) :
    let w := star (gaussian (ends e).1 u (ends e).1)
    let V := fun f => view e u (derive p e f)
    ((displaced e s F u).coeff (p-1)).coeff 0 =
      V (regular (ends e).1 (ends e).2 F s) +
        w * V (plusBars e s F - common e (twoBars e s F)) +
        w*w * V (twoBars e s F) := by
  rw [displaced_coeff e s F u hp]
  simp

end
end FQHEResearch.StaticD05.Four
