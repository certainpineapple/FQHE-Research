import FQHEResearch.ChargedB02PowerLowerPair

namespace FQHEResearch.PowerQP
open MvPolynomial

noncomputable def pairs (s : ℕ) :
    (p : ℕ)→(Fin (p+1)→ℂ)→
      (MvPolynomial (Fin (2*p+2)) ℂ→ₗ[ℂ]MvPolynomial (Fin 0) ℂ)
  | 0,z=>chargedPowerPairReduction s 0 (z 0)
  | p+1,z=>(pairs s p (Fin.tail z)).comp
      (chargedPowerPairReduction s (2*p+2) (z 0))

noncomputable def pairScalar (s : ℕ) :
    (p : ℕ)→(Fin (p+1)→ℂ)→Polynomial ℂ→ℂ
  | 0,z,W=>chargedPowerPairScalar s 1*(W.eval (z 0))^2
  | p+1,z,W=>chargedPowerPairScalar s 1*(W.eval (z 0))^2*
    pairScalar s p (Fin.tail z) (W*(Polynomial.X-Polynomial.C (z 0))^(2*s))

theorem pairs_Cmul (s p : ℕ) (z : Fin (p+1)→ℂ)
    (c : ℂ) (H : MvPolynomial (Fin (2*p+2)) ℂ) :
    pairs s p z (MvPolynomial.C c*H)=
      MvPolynomial.C c*pairs s p z H := by
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
    (pairs s p z).map_smul c H

theorem pair_physical (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I]
    (A B : I→Polynomial ℂ) (p : ℕ) (z : Fin (p+1)→ℂ)
    (T : (Fin (2*p+2)→I)→ℂ) (hAlt : chargedTensorAlt T) (W : Polynomial ℂ) :
    pairs s p z
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) W*chargedVandermonde^s))=
      MvPolynomial.C (pairScalar s p z W*chargedQPLowerPairChain (pairA s A B) B p z T) := by
  classical
  induction p generalizing W with
  | zero => exact pairTerminal s hs A B T hAlt (z 0) W
  | succ p ih =>
    let w := z 0
    let U := chargedQPPairContraction T (pairA s A B) B w
    let V := W*(Polynomial.X-Polynomial.C w)^(2*s)
    let Q : MvPolynomial (Fin (2*p+2)) ℂ :=
      chargedQPProjectOnList A B (fun _=>0) U (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) V*chargedVandermonde^s)
    let T0 : (Fin (2*p+4)→I)→ℂ := T
    let P : MvPolynomial (Fin (2*p+4)) ℂ :=
      chargedQPWeight (2*p+4) W*(chargedVandermonde : MvPolynomial (Fin (2*p+4)) ℂ)^s
    change pairs s p (Fin.tail z)
      (chargedPowerPairReduction s (2*p+2) w
        (chargedQPProjectOnList A B (fun _=>0) T0 (List.finRange (2*p+4)) P))=_
    have hstep : chargedPowerPairReduction s (2*p+2) w
        (chargedQPProjectOnList A B (fun _=>0) T0 (List.finRange (2*p+4)) P)=
        MvPolynomial.C (chargedPowerPairScalar s 1*(W.eval w)^2)*Q :=
      pairStep s hs (q:=2*p+1) A B T0 hAlt w W
    rw [hstep,pairs_Cmul]
    have hi := ih (Fin.tail z) U (chargedQPPairContraction_alt T hAlt (pairA s A B) B w) V
    change pairs s p (Fin.tail z) Q=_ at hi
    rw [hi]
    simp only [pairScalar,chargedQPLowerPairChain]
    dsimp only [w,U,V]
    simp only [map_mul]
    ring

theorem mixed_physical (s : ℕ) (hs : 1 ≤ s) {I : Type*} [Fintype I]
    (A B C : I→Polynomial ℂ) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (p h : ℕ) (z : Fin h→ℂ) (v : Fin (p+1)→ℂ)
    (T : (Fin (2*p+1+3*h+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h→T r=0) (W : Polynomial ℂ) :
    pairs s p v
      (trimers s (2*p+1) h z
        (chargedQPProjectOnList A B C T (chargedQPTrimerList (2*p+1) h)
          (chargedQPWeight (2*p+1+3*h+1) W*chargedVandermonde^s)))=
      MvPolynomial.C (trimerScalar s h z W*
        pairScalar s p v (trimerWeight s h z W)*
        chargedQPLowerPairChain (pairA s A B) B p v (chargedQPTrimerChain (trimerA s A B) B C high (2*p+1) h z T)) := by
  rw [trimer_physical s hs A B C high hL (2*p+1) h z T hAlt hT W,
    pairs_Cmul]
  let U := chargedQPTrimerChain (trimerA s A B) B C high (2*p+1) h z T
  let V := trimerWeight s h z W
  have ha : chargedTensorAlt U := chargedQPTrimerChain_alt (trimerA s A B) B C high _ h z T hAlt
  have hc : ∀ r,chargedQPTupleHighCount high r≠0→U r=0 :=
    chargedQPTrimerChain_count (trimerA s A B) B C high _ h z T hT
  change MvPolynomial.C (trimerScalar s h z W)*
    pairs s p v
      (chargedQPProjectOnList A B C U (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) V*chargedVandermonde^s))=_
  rw [chargedQPProjectOnList_noHigh A B C high hL U hc,
    pair_physical s hs A B p v U ha V]
  simp only [map_mul]
  dsimp only [U,V]
  ring

end FQHEResearch.PowerQP
