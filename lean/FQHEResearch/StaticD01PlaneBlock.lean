import FQHEResearch.StaticD01PlaneOrbitals
import FQHEResearch.StaticD01Physical

/-! Fixed total physical angular degree in the oscillator basis. -/

namespace FQHEResearch.StaticD01.Plane
open MeasureTheory LinearMap Polynomial
noncomputable section

/-- For total degree d, ∑ rᵢ = d + ∑ ℓᵢ ≤ d+n. -/
def bound (n : ℕ) (d : ℤ) : ℕ := (d + n).toNat

abbrev Config (n : ℕ) (d : ℤ) := Fin n → Orb (bound n d)

def degree {n : ℕ} {d : ℤ} (r : Config n d) : ℤ :=
  (∑ i, ((r i).2.val : ℤ)) - ∑ i, ((r i).1.val : ℤ)

/-- Coordinates use normalized orbitals. -/
def block (p n : ℕ) (d : ℤ) : Submodule ℂ (EuclideanSpace ℂ (Config n d)) where
  carrier := {x | (∀ r : Config n d, degree (d := d) r ≠ d → x r = 0) ∧
    ∀ r (i j : Fin n), i ≠ j → x (r ∘ Equiv.swap i j) = -(-1 : ℂ)^p * x r}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · intro r hr
      simp [hx r hr, hy r hr]
    · intro r i j hij
      simp [hx' r i j hij, hy' r i j hij, mul_add]
  smul_mem' := by
    rintro k x ⟨hx,hx'⟩
    constructor
    · intro r hr
      simp [hx r hr]
    · intro r i j hij
      simp [hx' r i j hij, mul_left_comm]

variable {p n : ℕ} {d : ℤ}

def low (p n : ℕ) (d : ℤ) : Submodule ℂ (block p n d) where
  carrier := {x | ∀ r : Config n d, (∃ i, (r i).1 ≠ 0) → x.val r = 0}
  zero_mem' := by intros r _; simp
  add_mem' := by
    intro x y hx hy r hr
    simp [hx r hr, hy r hr]
  smul_mem' := by
    intro k x hx r hr
    simp [hx r hr]

/-- A spectator tuple is stored once by putting zeros in the interacting pair. -/
abbrev Test (p n : ℕ) (d : ℤ) :=
  {b : Channel n p × Config n d //
    b.2 b.1.1.val.1 = (0,0) ∧ b.2 b.1.1.val.2 = (0,0)}

def fill (l : Test p n d) (a b : Orb (bound n d)) : Config n d :=
  Function.update (Function.update l.val.2 l.val.1.1.val.1 a) l.val.1.1.val.2 b

def pairNorm {R : ℕ} (a b : Orb R) : ℂ :=
  (Real.sqrt (Nat.factorial a.2.val * (Nat.factorial b.2.val : ℝ)) : ℂ)

def testCoeff (l : Test p n d) (a b : Orb (bound n d)) : block p n d →ₗ[ℂ] ℂ where
  toFun x := x.val (fill l a b) / pairNorm a b
  map_add' x y := by simp [add_div]
  map_smul' k x := by simp [mul_div_assoc]

def coeffAt {A : Type*} [CommRing A] (o : Order p) (P : Series A) : A :=
  (P.coeff o.val.1.val).coeff o.val.2.val

/-- Extract [ξ^a ξ̄^b] from the two physical shifted orbitals at w. -/
def pairJet (l : Test p n d) (x : block p n d) (z : ℂ) : ℂ :=
  ∑ a, ∑ b, testCoeff l a b x * coeffAt l.val.1.2
    (physicalOrb a (-1) z * physicalOrb b 1 z)

def weightedPair (l : Test p n d) : block p n d →ₗ[ℂ] FunctionSpace where
  toFun x := ∑ a, ∑ b, testCoeff l a b x • coeffAt l.val.1.2
    (weightedOrb a (-1) * weightedOrb b 1)
  map_add' x y := by
    simp only [map_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact add_smul (testCoeff l a b x) (testCoeff l a b y)
      (coeffAt l.val.1.2 (weightedOrb a (-1) * weightedOrb b 1))
  map_smul' k x := by
    simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_assoc]

end
end FQHEResearch.StaticD01.Plane
