import FQHEResearch.ChargedB02QPTrimerContractionCount

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Exact physical recurrence for the three one-high head cubes on
actual projection of W-weighted Δ². It produces the true contracted
tensor and updates W by the sixth-power cross factor. This is the
surviving part in the global fixed-high-count induction. -/
theorem chargedQPProjectOnList_oneHighCube {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→ℂ[X]) (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (L U : Finset I) (hL : ∀ i∈L,C i=0)
    (w : ℂ) (W : ℂ[X]) :
    let P := chargedQPWeight (q+4) W*(chargedVandermonde : MvPolynomial (Fin (q+4)) ℂ)^2
    let F := fun i j k=>chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l
      (chargedQPTripleHeadValue A B C w P i j k)
    chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
      MvPolynomial.C (132*(W.eval w)^3)*
      chargedQPProjectOnList A B C (fun u=>chargedQPTrimerContraction L U T u A B C w) l
        (chargedQPWeight (q+1) (W*(X-Polynomial.C w)^6)*(chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2) := by
  classical
  dsimp only
  let P : MvPolynomial (Fin (q+4)) ℂ := chargedQPWeight (q+4) W*chargedVandermonde^2
  let H : MvPolynomial (Fin (q+4)) ℂ := chargedQPWeight (q+4) W*chargedTripleSpectatorFactor (q+1)
  let K := chargedQPTripleHeadValue A B C w P
  let F := fun i j k=>chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l (K i j k)
  let T' : (Fin (q+1)→I)→ℂ := fun u=>chargedQPTrimerContraction L U T u A B C w
  let Q : MvPolynomial (Fin (q+1)) ℂ :=
    chargedQPWeight (q+1) (W*(X-Polynomial.C w)^6)*chargedVandermonde^2
  change chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
    MvPolynomial.C (132*(W.eval w)^3)*chargedQPProjectOnList A B C T' l Q
  have hp : P=(chargedTripleLocalDelta (q+1))^2*H := by
    dsimp only [P,H]
    rw [chargedVandermonde_sq_three_heads]
    ring
  have hlocal (u : Fin (q+1)→I) :
      chargedQPOneHighTripleSum L U T u K=
        MvPolynomial.C (132*(W.eval w)^3)*(MvPolynomial.C (T' u)*Q) := by
    unfold K
    rw [hp]
    have hh := chargedQPOneHighTrimer_physical L U T hAlt u A B C hL w H
    change chargedQPOneHighTripleSum L U T u (chargedQPTripleHeadValue A B C w
      ((chargedTripleLocalDelta (q+1))^2*H)) =
      MvPolynomial.C (132*(W.eval w)^3)*(MvPolynomial.C (T' u)*Q)
    change chargedQPOneHighTripleSum L U T u (chargedQPTripleHeadValue A B C w
      ((chargedTripleLocalDelta (q+1))^2*H))=
      MvPolynomial.C (132*T' u)*chargedTripleSpecialize (q+1) w H at hh
    rw [hh]
    have hW : chargedTripleSpecialize (q+1) w H=MvPolynomial.C ((W.eval w)^3)*Q :=
      chargedQPWeight_tripleFactor (q+1) W w
    rw [hW]
    simp only [map_mul]
    ring
  have hf :
      chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F=
        ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B C u l
          (chargedQPOneHighTripleSum L U T u K) := by
    unfold chargedQPTripleCube F
    rw [chargedQPProjectOnList_cube_fubini,chargedQPProjectOnList_cube_fubini,
      chargedQPProjectOnList_cube_fubini]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [←chargedQPSecondRowsApply_add,←chargedQPSecondRowsApply_add]
    have he := chargedQPOneHighTripleSum_of_cubes L U T hAlt u K
    unfold chargedQPTripleCube at he
    rw [he]
  rw [hf]
  unfold chargedQPProjectOnList
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [hlocal u,chargedQPSecondRowsApply_Cmul,chargedQPSecondRowsApply_Cmul]

end FQHEResearch
