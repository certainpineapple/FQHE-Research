import FQHEResearch.ChargedPartialDerivative
import FQHEResearch.ChargedDeltaFactor

namespace FQHEResearch
open MvPolynomial

theorem chargedPartial_sub {q : ℕ} (i : Fin (q+1))
    (p r : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (p-r)=chargedPartial i p-chargedPartial i r := by
  apply eq_sub_of_add_eq
  rw [←chargedPartial_add,sub_add_cancel]

theorem chargedPartial_difference_left {q : ℕ} (i j : Fin (q+1)) (hne : i≠j) :
    chargedPartial i (chargedDifference i j)= -1 := by
  simp [chargedDifference,chargedPartial_sub,chargedPartial_X,Ne.symm hne]

theorem chargedPartial_difference_right {q : ℕ} (i j : Fin (q+1)) (hne : i≠j) :
    chargedPartial j (chargedDifference i j)=1 := by
  simp [chargedDifference,chargedPartial_sub,chargedPartial_X,hne]

theorem chargedPairJet_left {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i ((chargedDifference i j)^2*H)=
      -2*chargedDifference i j*H+(chargedDifference i j)^2*chargedPartial i H := by
  simp only [pow_two,chargedPartial_mul,chargedPartial_difference_left i j hne]
  ring

theorem chargedPairJet_right {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial j ((chargedDifference i j)^2*H)=
      2*chargedDifference i j*H+(chargedDifference i j)^2*chargedPartial j H := by
  simp only [pow_two,chargedPartial_mul,chargedPartial_difference_right i j hne]
  ring

theorem chargedPairJet_mixed {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPartial i (chargedPartial j ((chargedDifference i j)^2*H)) =
      -2*H+2*chargedDifference i j*(chargedPartial i H-chargedPartial j H)+
        (chargedDifference i j)^2*chargedPartial i (chargedPartial j H) := by
  rw [chargedPairJet_right i j hne]
  have h2 : chargedPartial i (2 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
    simpa using chargedPartial_C i 2
  simp only [pow_two,chargedPartial_add,chargedPartial_mul,h2,
    chargedPartial_difference_left i j hne]
  ring

end FQHEResearch
