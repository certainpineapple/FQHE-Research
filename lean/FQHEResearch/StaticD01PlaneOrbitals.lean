import FQHEResearch.StaticD01PlaneRadial
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! The planar orbitals z^r and (z̄−∂z)z^r, in homogeneous coordinates. -/

namespace FQHEResearch.StaticD01.Plane
open MeasureTheory LinearMap Polynomial
noncomputable section

abbrev Orb (R : ℕ) := Fin 2 × Fin (R+1)

variable {R : ℕ} {A : Type*} [CommRing A]

/-- Total degree R+1, including a homogenizing coordinate h. -/
def homogeneous (l : Orb R) (h a b : A) : A :=
  let r := l.2.val
  if l.1 = 0 then h ^ (R+1-r) * a ^ r
  else h ^ (R-r) * a ^ r * b - (r : A) * h ^ (R+1-(r-1)) * a ^ (r-1)

theorem homogeneous_scale (l : Orb R) (h a b : A) :
    homogeneous l h (h*a) (h*b) = h ^ (R+1) * homogeneous l 1 a b := by
  have ha : l.2.val ≤ R := Nat.le_of_lt_succ l.2.isLt
  unfold homogeneous
  dsimp only
  split_ifs
  · rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), one_pow, one_mul]
  · simp only [mul_pow, one_pow, one_mul, ← mul_assoc]
    rw [← pow_add, Nat.sub_add_cancel ha]
    have h₁ : h ^ (R+1-(l.2.val-1)) * h ^ (l.2.val-1) = h ^ (R+1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [mul_assoc (l.2.val : A), h₁]
    ring

def c (a : A) : Series A := C (C a)

def shiftedOrb (l : Orb R) (h a b ε : A) : Series A :=
  homogeneous l (c h) (c a + c (ε*h) * X) (c b + c (ε*h) * C X)

theorem shifted_scale (l : Orb R) (h a b ε : A) :
    shiftedOrb l h (h*a) (h*b) ε = c h ^ (R+1) * shiftedOrb l 1 a b ε := by
  unfold shiftedOrb
  simp only [mul_one, c, map_mul, map_one]
  rw [mul_comm (C (C ε) : Series A) (C (C h)), mul_assoc (C (C h)) (C (C ε)) X,
    mul_assoc (C (C h)) (C (C ε)) (C X), ← mul_add, ← mul_add, homogeneous_scale]

def atPoint (s : Disk) : Series FunctionSpace →+* Series ℂ :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (ContinuousMap.evalAlgHom ℂ ℂ s).toRingHom)

theorem coeff_atPoint (s : Disk) (P : Series FunctionSpace) (a b : ℕ) :
    (((atPoint s P).coeff a).coeff b) = (P.coeff a).coeff b s := by
  simp only [atPoint, coe_mapRingHom, coeff_map]
  rfl

theorem atPoint_c (s : Disk) (f : FunctionSpace) : atPoint s (c f) = c (f s) := by
  simp only [atPoint, c, coe_mapRingHom, Polynomial.map_C]
  rfl

def weightedOrb (l : Orb R) (ε : ℂ) : Series FunctionSpace :=
  shiftedOrb l t (w (R+1)) (star (w (R+1))) (ContinuousMap.const _ ε)

def physicalOrb (l : Orb R) (ε z : ℂ) : Series ℂ := shiftedOrb l 1 z (star z) ε

theorem weightedOrb_eval (l : Orb R) (ε : ℂ) (s : Disk) :
    atPoint s (weightedOrb l ε) =
      c (t s) ^ (R+1) * physicalOrb l ε (center (R+1) s) := by
  have hx : atPoint s X = X := by simp [atPoint]
  have hy : atPoint s (C X) = C X := by simp [atPoint]
  have ht : star (t s) = t s := Complex.conj_ofReal _
  have he (a b : Series FunctionSpace) :
      atPoint s (homogeneous l (c t) a b) =
      homogeneous l (c (t s)) (atPoint s a) (atPoint s b) := by
    unfold homogeneous
    dsimp only
    split_ifs <;> simp only [map_mul, map_sub, map_pow, map_natCast, atPoint_c]
  unfold weightedOrb shiftedOrb
  rw [he]
  simp only [map_add, map_mul, atPoint_c, hx, hy, ContinuousMap.star_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, w_apply, star_mul, ht]
  rw [mul_comm (star (center (R+1) s)) (t s)]
  exact shifted_scale l (t s) (center (R+1) s) (star (center (R+1) s)) ε

end
end FQHEResearch.StaticD01.Plane
