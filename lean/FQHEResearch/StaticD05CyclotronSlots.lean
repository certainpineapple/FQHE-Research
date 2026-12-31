import FQHEResearch.StaticD04Derivative
import FQHEResearch.StaticD05Relative

/-! One guiding-to-coordinate cyclotron expansion. The triangular change
of polynomial coefficients is invertible on every bit string, independently
of any contact, normalization or statistics assumptions. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {n : ℕ}

/-- Apply the factor zbar_i - ∂_i in the i-th cyclotron slot.
At an occupied bar slot the leading coefficient is unchanged. -/
def physicalOne (i : Fin n) (F : Wave n) (s : Pattern n) : P n :=
  if s i = true then F s else F s - pderiv i (F (Function.update s i true))

/-- The inverse triangular change has a plus derivative. -/
def guidingOne (i : Fin n) (F : Wave n) (s : Pattern n) : P n :=
  if s i = true then F s else F s + pderiv i (F (Function.update s i true))

theorem guidingOne_physicalOne (i : Fin n) (F : Wave n) :
    guidingOne i (physicalOne i F) = F := by
  funext s
  cases h : s i <;> simp [guidingOne,physicalOne,h]

theorem physicalOne_guidingOne (i : Fin n) (F : Wave n) :
    physicalOne i (guidingOne i F) = F := by
  funext s
  cases h : s i <;> simp [guidingOne,physicalOne,h]

def physicalSlots (l : List (Fin n)) (F : Wave n) : Wave n :=
  l.foldr physicalOne F

def guidingSlots (l : List (Fin n)) (F : Wave n) : Wave n :=
  l.foldl (fun G i => guidingOne i G) F

theorem guidingSlots_physicalSlots (l : List (Fin n)) (F : Wave n) :
    guidingSlots l (physicalSlots l F) = F := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change guidingSlots l (guidingOne i (physicalOne i (physicalSlots l F))) = F
    rw [guidingOne_physicalOne,ih]

theorem physicalSlots_guidingSlots (l : List (Fin n)) (F : Wave n) :
    physicalSlots l (guidingSlots l F) = F := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    change physicalOne i (physicalSlots l (guidingSlots l (guidingOne i F))) = F
    rw [ih,physicalOne_guidingOne]

end
end FQHEResearch.StaticD05
