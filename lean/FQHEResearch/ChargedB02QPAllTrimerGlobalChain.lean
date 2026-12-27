import FQHEResearch.ChargedB02QPAllTrimerExactStep

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPAllTrimerChain {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) :
    (h : ℕ)→(Fin (h+1)→ℂ)→((Fin (2+3*h+1)→I)→ℂ)→ℂ
  | 0,z,T=>chargedQPTrimerContraction (chargedQPLowLabels I high)
      (chargedQPHighLabels I high) T Fin.elim0 A B C (z 0)
  | h+1,z,T=>chargedQPAllTrimerChain A B C high h (Fin.tail z)
    (fun u=>chargedQPTrimerContraction (chargedQPLowLabels I high)
      (chargedQPHighLabels I high) T u A B C (z 0))

noncomputable def chargedQPAllTrimerScalar :
    (h : ℕ)→(Fin (h+1)→ℂ)→ℂ[X]→ℂ
  | 0,z,W=>132*(W.eval (z 0))^3
  | h+1,z,W=>132*(W.eval (z 0))^3*
    chargedQPAllTrimerScalar h (Fin.tail z) (W*(X-C (z 0))^6)

/-- Complete actual entirely-trimer physical readout, with h+1
trimers and exactly h+1 high rows in every nonzero input coefficient.
Original n=3d is included, with no leftover pair or spectator. -/
theorem chargedQPAllTrimerReadout_physical {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (h : ℕ) (z : Fin (h+1)→ℂ)
    (T : (Fin (2+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h+1→T r=0) (W : ℂ[X]) :
    chargedQPAllTrimerReadout h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 h)
        (chargedQPWeight (2+3*h+1) W*chargedVandermonde^2))=
      MvPolynomial.C (chargedQPAllTrimerScalar h z W*chargedQPAllTrimerChain A B C high h z T) := by
  classical
  induction h generalizing W with
  | zero => exact chargedQPTripleTerminal_weighted A B C high hL T hAlt hT (z 0) W
  | succ h ih =>
    rw [chargedQPAllTrimerReadout_exact_step A B C high hL h z T hAlt hT W]
    let U : (Fin (2+3*h+1)→I)→ℂ := fun u=>
      chargedQPTrimerContraction (chargedQPLowLabels I high) (chargedQPHighLabels I high) T u A B C (z 0)
    let V := W*(X-Polynomial.C (z 0))^6
    have ha : chargedTensorAlt U := chargedQPTrimerContraction_alt _ _ T hAlt A B C (z 0)
    have hc : ∀ r,chargedQPTupleHighCount high r≠h+1→U r=0 :=
      chargedQPTrimerContraction_count high (h+1) T hT A B C (z 0)
    have he := ih (Fin.tail z) U ha hc V
    change MvPolynomial.C (132*(W.eval (z 0))^3)*
      chargedQPAllTrimerReadout h (Fin.tail z)
        (chargedQPProjectOnList A B C U (chargedQPTrimerList 2 h)
          (chargedQPWeight (2+3*h+1) V*chargedVandermonde^2))=_
    rw [he]
    simp only [chargedQPAllTrimerScalar,chargedQPAllTrimerChain,map_mul]
    dsimp only [U,V]
    ring

end FQHEResearch
