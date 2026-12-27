import FQHEResearch.ChargedB02QPLowerPairTerminalChain

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPTrimerChain {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→((Fin (n+3*h+1)→I)→ℂ)→((Fin (n+1)→I)→ℂ)
  | 0,_,T=>T
  | h+1,z,T=>chargedQPTrimerChain A B C high n h (Fin.tail z)
    (fun u=>chargedQPTrimerContraction (chargedQPLowLabels I high)
      (chargedQPHighLabels I high) T u A B C (z 0))

noncomputable def chargedQPTrimerWeight :
    (h : ℕ)→(Fin h→ℂ)→ℂ[X]→ℂ[X]
  | 0,_,W=>W
  | h+1,z,W=>chargedQPTrimerWeight h (Fin.tail z) (W*(X-C (z 0))^6)

noncomputable def chargedQPTrimerScalar :
    (h : ℕ)→(Fin h→ℂ)→ℂ[X]→ℂ
  | 0,_,_=>1
  | h+1,z,W=>132*(W.eval (z 0))^3*
    chargedQPTrimerScalar h (Fin.tail z) (W*(X-C (z 0))^6)

theorem chargedQPTrimerChain_alt {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (n+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedTensorAlt (chargedQPTrimerChain A B C high n h z T) := by
  induction h with
  | zero => exact hAlt
  | succ h ih => exact ih (Fin.tail z) _ (chargedQPTrimerContraction_alt _ _ T hAlt A B C (z 0))

theorem chargedQPTrimerChain_count {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (n+3*h+1)→I)→ℂ) (hT : ∀ r,chargedQPTupleHighCount high r≠h→T r=0) :
    ∀ u,chargedQPTupleHighCount high u≠0→chargedQPTrimerChain A B C high n h z T u=0 := by
  induction h with
  | zero => exact hT
  | succ h ih => exact ih (Fin.tail z) _ (chargedQPTrimerContraction_count high h T hT A B C (z 0))

/-- Actual exact global repeated trimer selection: all h trimers use
one high row, with genuine lower A/B and high C contraction, exact
cross-weight and scalar. No row-assignment hypothesis beyond the
fixed total high count. Nonempty remaining electrons. -/
theorem chargedQPTrimerReadout_physical {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (n h : ℕ) (z : Fin h→ℂ)
    (T : (Fin (n+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h→T r=0) (W : ℂ[X]) :
    chargedQPTrimerReadout n h z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList n h)
        (chargedQPWeight (n+3*h+1) W*chargedVandermonde^2))=
      MvPolynomial.C (chargedQPTrimerScalar h z W)*
        chargedQPProjectOnList A B C (chargedQPTrimerChain A B C high n h z T) (List.finRange (n+1))
          (chargedQPWeight (n+1) (chargedQPTrimerWeight h z W)*chargedVandermonde^2) := by
  induction h generalizing W with
  | zero =>
    simp only [chargedQPTrimerReadout,chargedQPTrimerList,LinearMap.id_apply,
      chargedQPTrimerScalar,chargedQPTrimerChain,chargedQPTrimerWeight,map_one,one_mul]
  | succ h ih =>
    rw [chargedQPTrimerReadout_exact_step A B C high hL n h z T hAlt hT W]
    let U : (Fin (n+3*h+1)→I)→ℂ := fun u=>
      chargedQPTrimerContraction (chargedQPLowLabels I high) (chargedQPHighLabels I high) T u A B C (z 0)
    let V := W*(X-Polynomial.C (z 0))^6
    have ha : chargedTensorAlt U := chargedQPTrimerContraction_alt _ _ T hAlt A B C (z 0)
    have hc : ∀ r,chargedQPTupleHighCount high r≠h→U r=0 :=
      chargedQPTrimerContraction_count high h T hT A B C (z 0)
    have he := ih (Fin.tail z) U ha hc V
    change MvPolynomial.C (132*(W.eval (z 0))^3)*
      chargedQPTrimerReadout n h (Fin.tail z)
        (chargedQPProjectOnList A B C U (chargedQPTrimerList n h)
          (chargedQPWeight (n+3*h+1) V*chargedVandermonde^2))=_
    rw [he]
    simp only [chargedQPTrimerScalar,chargedQPTrimerChain,chargedQPTrimerWeight,map_mul]
    dsimp only [U,V]
    simp only [mul_assoc]

/-- Exact combined trimer/remaining-pair physical readout in original
n≥3d with a nonzero number of pairs. The argument h is the number
of trimers and p+1 the number of pairs. The right side is a scalar
times the complete contraction of a physical row tensor. -/
theorem chargedQPTrimerPairReadout_physical {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (T : (Fin (2*p+1+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h→T r=0) (W : ℂ[X]) :
    chargedQPLowerPairReadout p v
      (chargedQPTrimerReadout (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h)
          (chargedQPWeight (2*p+1+3*h+1) W*chargedVandermonde^2)))=
      MvPolynomial.C (chargedQPTrimerScalar h z W*
        chargedQPLowerPairScalar p v (chargedQPTrimerWeight h z W)*
        chargedQPLowerPairChain A B p v (chargedQPTrimerChain A B C high (2*p+1) h z T)) := by
  rw [chargedQPTrimerReadout_physical A B C high hL (2*p+1) h z T hAlt hT W,
    chargedQPLowerPairReadout_Cmul]
  let U := chargedQPTrimerChain A B C high (2*p+1) h z T
  let V := chargedQPTrimerWeight h z W
  have ha : chargedTensorAlt U := chargedQPTrimerChain_alt A B C high _ h z T hAlt
  have hc : ∀ r,chargedQPTupleHighCount high r≠0→U r=0 :=
    chargedQPTrimerChain_count A B C high _ h z T hT
  change MvPolynomial.C (chargedQPTrimerScalar h z W)*
    chargedQPLowerPairReadout p v
      (chargedQPProjectOnList A B C U (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) V*chargedVandermonde^2))=_
  rw [chargedQPProjectOnList_noHigh A B C high hL U hc,
    chargedQPLowerPairReadout_physical A B p v U ha V]
  simp only [map_mul]
  dsimp only [U,V]
  ring

end FQHEResearch
