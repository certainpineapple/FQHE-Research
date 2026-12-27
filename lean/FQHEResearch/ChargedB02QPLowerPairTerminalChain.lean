import FQHEResearch.ChargedB02QPLowerPairWeightedRecurrence

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Exact last two-electron physical extraction to a scalar polynomial,
with arbitrary mixed prior trimer/pair cross weight W. -/
theorem chargedQPLowerPair_terminal {I : Type*} [Fintype I]
    (A B : I→ℂ[X]) (T : (Fin 2→I)→ℂ) (hAlt : chargedTensorAlt T)
    (w : ℂ) (W : ℂ[X]) :
    chargedPairReduction 0 w
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange 2)
        (chargedQPWeight 2 W*chargedVandermonde^2))=
      MvPolynomial.C (4*(W.eval w)^2*chargedQPPairContraction T A B w Fin.elim0) := by
  classical
  let H := chargedQPWeight 2 W*chargedPairSpectatorFactor 0
  have he : chargedQPWeight 2 W*(chargedVandermonde : MvPolynomial (Fin 2) ℂ)^2 =
      (chargedDifference (0 : Fin 2) 1)^2*H := by
    rw [chargedVandermonde_sq_two_heads]
    dsimp only [H]
    ring
  rw [he]
  unfold chargedQPProjectOnList
  have hl : List.finRange 2=([0,1] : List (Fin 2)) := by decide
  rw [hl]
  simp only [map_sum,chargedPairReduction_C_mul,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum 0]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change (∑ u : Fin 0→I,∑ j : I,∑ i : I,
    MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*
      chargedPairReduction 0 w (chargedRowAt 0 (A i) (B i)
        (chargedRowAt 1 (A j) (B j) ((chargedDifference 0 1)^2*H))))=_
  simp_rw [chargedQPLowerPair_sum_physical A B T hAlt]
  let u : Fin 0→I := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→I))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
  have hH : chargedPairSpecialize 0 w H=MvPolynomial.C ((W.eval w)^2) := by
    have hh := chargedQPWeight_pairFactor 0 W w
    have hW0 : chargedQPWeight 0 (W*(X-C w)^4)=1 := by simp [chargedQPWeight]
    have hv0 : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
    simp only [hW0,hv0,one_pow,mul_one] at hh
    exact hh
  rw [hH]
  simp only [map_mul]
  dsimp only [u]
  ring

/-- Actual complete pair readout with p+1 groups, including zero
remaining electrons at the final pair. -/
noncomputable def chargedQPLowerPairReadout :
    (p : ℕ)→(Fin (p+1)→ℂ)→
      (MvPolynomial (Fin (2*p+2)) ℂ→ₗ[ℂ]MvPolynomial (Fin 0) ℂ)
  | 0,z=>chargedPairReduction 0 (z 0)
  | p+1,z=>(chargedQPLowerPairReadout p (Fin.tail z)).comp
      (chargedPairReduction (2*p+2) (z 0))

noncomputable def chargedQPLowerPairChain {I : Type*} [Fintype I] (A B : I→ℂ[X]) :
    (p : ℕ)→(Fin (p+1)→ℂ)→((Fin (2*p+2)→I)→ℂ)→ℂ
  | 0,z,T=>chargedQPPairContraction T A B (z 0) Fin.elim0
  | p+1,z,T=>chargedQPLowerPairChain A B p (Fin.tail z) (chargedQPPairContraction T A B (z 0))

noncomputable def chargedQPLowerPairScalar :
    (p : ℕ)→(Fin (p+1)→ℂ)→ℂ[X]→ℂ
  | 0,z,W=>4*(W.eval (z 0))^2
  | p+1,z,W=>4*(W.eval (z 0))^2*
    chargedQPLowerPairScalar p (Fin.tail z) (W*(X-C (z 0))^4)

theorem chargedQPLowerPairReadout_Cmul (p : ℕ) (z : Fin (p+1)→ℂ)
    (c : ℂ) (H : MvPolynomial (Fin (2*p+2)) ℂ) :
    chargedQPLowerPairReadout p z (MvPolynomial.C c*H)=
      MvPolynomial.C c*chargedQPLowerPairReadout p z H := by
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
    (chargedQPLowerPairReadout p z).map_smul c H

/-- Complete physical all-pair tail contraction on arbitrary lower
row space and exact mixed W. No κ-specific basis or equal group sizes
are assumed. This closes the nonzero-pair tail of original Eq9. -/
theorem chargedQPLowerPairReadout_physical {I : Type*} [Fintype I]
    (A B : I→ℂ[X]) (p : ℕ) (z : Fin (p+1)→ℂ)
    (T : (Fin (2*p+2)→I)→ℂ) (hAlt : chargedTensorAlt T) (W : ℂ[X]) :
    chargedQPLowerPairReadout p z
      (chargedQPProjectOnList A B (fun _=>0) T (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) W*chargedVandermonde^2))=
      MvPolynomial.C (chargedQPLowerPairScalar p z W*chargedQPLowerPairChain A B p z T) := by
  classical
  induction p generalizing W with
  | zero => exact chargedQPLowerPair_terminal A B T hAlt (z 0) W
  | succ p ih =>
    let w := z 0
    let U := chargedQPPairContraction T A B w
    let V := W*(X-C w)^4
    let Q : MvPolynomial (Fin (2*p+2)) ℂ :=
      chargedQPProjectOnList A B (fun _=>0) U (List.finRange (2*p+2))
        (chargedQPWeight (2*p+2) V*chargedVandermonde^2)
    let T0 : (Fin (2*p+4)→I)→ℂ := T
    let P : MvPolynomial (Fin (2*p+4)) ℂ :=
      chargedQPWeight (2*p+4) W*(chargedVandermonde : MvPolynomial (Fin (2*p+4)) ℂ)^2
    change chargedQPLowerPairReadout p (Fin.tail z)
      (chargedPairReduction (2*p+2) w
        (chargedQPProjectOnList A B (fun _=>0) T0 (List.finRange (2*p+4)) P))=_
    have hstep : chargedPairReduction (2*p+2) w
        (chargedQPProjectOnList A B (fun _=>0) T0 (List.finRange (2*p+4)) P)=
        MvPolynomial.C (4*(W.eval w)^2)*Q :=
      chargedQPLowerPair_weighted_recurrence (q:=2*p+1) A B T0 hAlt w W
    rw [hstep,chargedQPLowerPairReadout_Cmul]
    have hi := ih (Fin.tail z) U (chargedQPPairContraction_alt T hAlt A B w) V
    change chargedQPLowerPairReadout p (Fin.tail z) Q=_ at hi
    rw [hi]
    simp only [chargedQPLowerPairScalar,chargedQPLowerPairChain]
    dsimp only [w,U,V]
    simp only [map_mul]
    ring

end FQHEResearch
