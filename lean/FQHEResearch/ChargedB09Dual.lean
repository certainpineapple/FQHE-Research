import FQHEResearch.ChargedB09Pairing
import FQHEResearch.ChargedB09Singlet
import Mathlib.Data.Int.Cast.Field

/-! Translation certificates for the missing singlet. The domain is
not restricted to a chosen basis of the highest-weight subspace. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K]

theorem pairing_scale (x : ℕ → K) (c : ℤ) (a : List Term) :
    pairing x (scale c a) = (c : K) * pairing x a := by
  induction a with
  | nil => simp [scale, pairing]
  | cons t ts ih =>
    change pairing x ((t.1,c*t.2) :: scale c ts) = _
    simp only [pairing, ih, Int.cast_mul, mul_add, mul_assoc]

/-- Highest weight in the input exterior power, in the Slater basis.
The two Vandermonde masks are full on every electronic readout. -/
def Highest (k : ℕ) (x : ℕ → K) : Prop :=
  ∀ q, pairing x (trans k q) = 0

def liftRows (x : ℕ → K) (r : ℕ) : K := x (r / 65536)

theorem pairing_correction {k : ℕ} {x : ℕ → K} (h : Highest k x) (u : List Term) :
    pairing x (correction k u) = 0 := by
  induction u with
  | nil => rfl
  | cons t ts ih =>
    change pairing x (scale t.2 (trans k t.1) ++ correction k ts) = _
    rw [pairing_append, pairing_scale, h, mul_zero, ih, zero_add]

theorem pairing_lift (x : ℕ → K) (a : List Term) :
    pairing (liftRows x) a =
    pairing x (a.map fun t => (t.1 / 65536,t.2)) := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp only [pairing, ih, List.map_cons]; rfl

def relation (y : Probe → K) :=
  555653 * y p0 + 2038020 * y p1 + 24059 * y p2 + 35035 * y p3

theorem pairing_test (x : ℕ → K) (f : Probe → List Term) :
    pairing x (test (f p0) (f p1) (f p2) (f p3)) =
      relation (fun p => pairing x (f p)) := by
  simp only [relation, test, pairing_append, pairing_scale, Int.cast_ofNat]

theorem of_identity [NoZeroDivisors K] [CharZero K] {k : ℕ} {x : ℕ → K}
    (hx : Highest k x) {m : ℤ} (hm : m ≠ 0) {u : List Term} {f : Probe → List Term}
    (h : identity k m u (f p0) (f p1) (f p2) (f p3) = true) :
    relation (fun p => pairing (liftRows x) (f p)) = 0 := by
  unfold identity at h
  have he := congrArg (pairing x) (eq_of_beq h)
  rw [pairing_combine, pairing_append, pairing_correction hx, add_zero, pairing_scale,
    ← pairing_lift, pairing_test, pairing] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hm)

end FQHEResearch.ChargedB09
