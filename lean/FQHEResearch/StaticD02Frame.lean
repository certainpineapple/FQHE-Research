import FQHEResearch.StaticD02Transport

/-! Separate holomorphic and antiholomorphic relative coordinates at a point. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Polynomial

def frame (e : Pair n) (α : ℂ) (a b : Fin n → ℂ) (k : Fin n) : ℂ[X] :=
  let i := e.val.1
  let j := e.val.2
  if k = i then C (a i) - C (α * b i) * X
  else if k = j then C (a i) + C (α * b i) * X
  else C (a k)

def ξ : ℂ[X] →+* Series ℂ := mapRingHom C

def η : ℂ[X] →+* Series ℂ := C

def scale (M : ℕ) := (Real.sqrt M : ℂ)⁻¹

def uAt (s : Sample n) (i : Fin n) := u i s
def vAt (s : Sample n) (i : Fin n) := v i s

def hu (e : Pair n) (s : Sample n) (M : ℕ) :=
  frame e (scale M) (uAt s) (fun i => -star (vAt s i))

def hv (e : Pair n) (s : Sample n) (M : ℕ) :=
  frame e (scale M) (vAt s) (fun i => star (uAt s i))

def au (e : Pair n) (s : Sample n) (M : ℕ) :=
  frame e (scale M) (fun i => star (uAt s i)) (fun i => -vAt s i)

def av (e : Pair n) (s : Sample n) (M : ℕ) :=
  frame e (scale M) (fun i => star (vAt s i)) (uAt s)

theorem point_shifted (e : Pair n) (s : Sample n) (M : ℕ)
    (a b : Fin n → SphereField n) (bar : Bool) :
    point s ∘ shifted e M a b bar =
      (if bar then η else ξ) ∘ frame e (scale M) (fun i => a i s) (fun i => b i s) := by
  funext i
  have hc (f : SphereField n) : point s (C (C f)) = C (C (f s)) := by simp [point]
  have hx : point s X = X := by simp [point]
  have hy : point s (C X) = C X := by simp [point]
  cases bar <;> simp only [Function.comp_apply, shifted, displace, frame, Bool.false_eq_true,
    if_false, if_true] <;> split_ifs <;>
    simp only [map_sub, map_add, map_mul, hc, hx, hy, ContinuousMap.mul_apply,
      ContinuousMap.const_apply, scale, η, ξ, coe_mapRingHom, Polynomial.map_C, Polynomial.map_X]

theorem pairAt_frame (M : ℕ) (e : Pair n) (s : Sample n) (T : Table n m) :
    pairAt M e s T =
      expand m (ξ ∘ hu e s M) (ξ ∘ hv e s M) (η ∘ au e s M) (η ∘ av e s M) T := by
  rw [pairAt, map_expand _ (point_scalar s)]
  simp only [jetU, jetV, jetBarU, jetBarV, point_shifted]
  rfl

theorem delta_frame (M : ℕ) (e : Pair (q+1)) (s : Sample (q+1)) :
    point s (delta (jetU e M) (jetV e M)) = ξ (delta (hu e s M) (hv e s M)) := by
  have hc (z : ℂ) : ξ (algebraMap ℂ ℂ[X] z) = algebraMap ℂ (Series ℂ) z := by
    change ξ (C z) = C (C z)
    simp [ξ]
  rw [map_delta _ (point_scalar s), map_delta _ hc]
  simp only [jetU, jetV, point_shifted]
  rfl

theorem frame_zero (e : Pair n) (α : ℂ) (a b : Fin n → ℂ) :
    constantCoeff ∘ frame e α a b = a ∘ chargedCollapse e.val.1 e.val.2 := by
  funext i
  simp only [Function.comp_apply, frame, chargedCollapse]
  split_ifs <;> simp_all

end
end FQHEResearch.StaticD02
