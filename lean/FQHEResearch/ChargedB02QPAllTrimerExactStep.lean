import FQHEResearch.ChargedB02QPAllTrimerDeficit

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedQPAllTrimerReadout_Cmul (h : ℕ) (z : Fin (h+1)→ℂ)
    (c : ℂ) (P : MvPolynomial (Fin (2+3*h+1)) ℂ) :
    chargedQPAllTrimerReadout h z (MvPolynomial.C c*P)=
      MvPolynomial.C c*chargedQPAllTrimerReadout h z P := by
  simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
    (chargedQPAllTrimerReadout h z).map_smul c P

/-- Complete global one-step identity with exactly h+2 high rows and
h+2 prescribed trimers. Zero-high head cube cancels; all multi-high
head cubes cannot leave enough high rows for the remaining trimers
and vanish by the actual deficient readout theorem. Thus exactly
one high row contributes to each trimer, without assuming allocation. -/
theorem chargedQPAllTrimerReadout_exact_step {I : Type*} [Fintype I]
    (A B C : I→ℂ[X]) (high : I→Bool) (hL : ∀ i,high i=false→C i=0)
    (h : ℕ) (z : Fin (h+2)→ℂ)
    (T : (Fin (2+3*(h+1)+1)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (hT : ∀ r,chargedQPTupleHighCount high r≠h+2→T r=0)
    (W : ℂ[X]) :
    chargedQPAllTrimerReadout (h+1) z
      (chargedQPProjectOnList A B C T (chargedQPTrimerList 2 (h+1))
        (chargedQPWeight (2+3*(h+1)+1) W*chargedVandermonde^2))=
    MvPolynomial.C (132*(W.eval (z 0))^3)*
      chargedQPAllTrimerReadout h (Fin.tail z)
        (chargedQPProjectOnList A B C
          (fun u=>chargedQPTrimerContraction (chargedQPLowLabels I high)
             (chargedQPHighLabels I high) T u A B C (z 0))
          (chargedQPTrimerList 2 h)
          (chargedQPWeight (2+3*h+1) (W*(X-Polynomial.C (z 0))^6)*chargedVandermonde^2)) := by
  classical
  let q := 2+3*h
  let l := chargedQPTrimerList 2 h
  let P : MvPolynomial (Fin (q+4)) ℂ := chargedQPWeight (q+4) W*chargedVandermonde^2
  let L := chargedQPLowLabels I high
  let U := chargedQPHighLabels I high
  let F : I→I→I→MvPolynomial (Fin (q+1)) ℂ := fun i j k=>
    chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
      l (chargedQPTripleHeadValue A B C (z 0) P i j k)
  have hl (i : I) (hi : i∈L) : high i=false := by
    change i∈Finset.univ.filter (fun j : I=>high j=false) at hi
    exact (Finset.mem_filter.mp hi).2
  have hh (i : I) (hi : i∈U) : high i=true := by
    change i∈Finset.univ.filter (fun j : I=>high j=true) at hi
    exact (Finset.mem_filter.mp hi).2
  have hlow : chargedQPTripleCube L L L F=0 := by
    let S := chargedQPWeight (q+4) W*chargedTripleSpectatorFactor (q+1)
    have hp : P=(chargedTripleLocalDelta (q+1))^2*S := by
      dsimp only [P,S]
      rw [chargedVandermonde_sq_three_heads]
      ring
    unfold F
    rw [hp]
    exact chargedQPProjectOnList_lowCube_zero A B C T hAlt l L
      (fun i hi=>hL i (hl i hi)) (z 0) S
  have hbad (L₀ L₁ L₂ : Finset I)
      (hc : ∀ i∈L₀,∀ j∈L₁,∀ k∈L₂,
        2≤(if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0)) :
      chargedQPAllTrimerReadout h (Fin.tail z) (chargedQPTripleCube L₀ L₁ L₂ F)=0 := by
    simp only [chargedQPTripleCube,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    let T' : (Fin (q+1)→I)→ℂ := fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))
    have hT' : ∀ u,h+1≤chargedQPTupleHighCount high u→T' u=0 := by
      intro u hu
      apply hT
      rw [chargedQPTupleHighCount_triple]
      have hv := hc i hi j hj k hk
      omega
    have ha' : chargedTensorAlt T' := chargedQPTripleSlice_alt T hAlt i j k
    obtain ⟨R,hR⟩ := chargedQPTripleRows_deltaSq_tail (q+1) (z 0)
      (Fin.cons (A i) (Fin.cons (A j) (Fin.cons (A k) Fin.elim0)))
      (Fin.cons (B i) (Fin.cons (B j) (Fin.cons (B k) Fin.elim0)))
      (Fin.cons (C i) (Fin.cons (C j) (Fin.cons (C k) Fin.elim0))) (chargedQPWeight (q+4) W)
    have he : chargedQPTripleHeadValue A B C (z 0) P i j k=
        (chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2*R := by
      have hp : P=(chargedVandermonde : MvPolynomial (Fin (q+4)) ℂ)^2*chargedQPWeight (q+4) W := by
        dsimp only [P]
        ring
      rw [hp]
      exact hR
    change chargedQPAllTrimerReadout h (Fin.tail z)
      (chargedQPProjectOnList A B C T' l (chargedQPTripleHeadValue A B C (z 0) P i j k))=0
    rw [he]
    exact chargedQPAllTrimerReadout_deficient A B C high hL h (Fin.tail z) T' ha' hT' R
  have hb01 (X : Finset I) :
      chargedQPAllTrimerReadout h (Fin.tail z) (chargedQPTripleCube U U X F)=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh i hi,hh j hj,if_true]
    omega
  have hb02 (X : Finset I) :
      chargedQPAllTrimerReadout h (Fin.tail z) (chargedQPTripleCube U X U F)=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh i hi,hh k hk,if_true]
    omega
  have hb12 (X : Finset I) :
      chargedQPAllTrimerReadout h (Fin.tail z) (chargedQPTripleCube X U U F)=0 := by
    apply hbad
    intro i hi j hj k hk
    simp only [hh j hj,hh k hk,if_true]
    omega
  change chargedQPAllTrimerReadout h (Fin.tail z)
    (chargedTripleExtract (q+1) (z 0)
      (chargedQPProjectOnList A B C T
        (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) P))=_
  rw [chargedQPProjectOnList_triple]
  change chargedQPAllTrimerReadout h (Fin.tail z)
    (chargedQPTripleCube Finset.univ Finset.univ Finset.univ F)=_
  rw [chargedQPTripleCube_split high]
  change chargedQPAllTrimerReadout h (Fin.tail z)
    (chargedQPTripleCube L L L F+
     chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+
     chargedQPTripleCube L L U F+chargedQPTripleCube U U L F+
     chargedQPTripleCube U L U F+chargedQPTripleCube L U U F+
     chargedQPTripleCube U U U F)=_
  simp only [map_add,hlow,map_zero,hb01,hb02,hb12,zero_add,add_zero]
  rw [←map_add,←map_add]
  have he := chargedQPProjectOnList_oneHighCube A B C T hAlt l L U
    (fun i hi=>hL i (hl i hi)) (z 0) W
  change (chargedQPTripleCube U L L F+chargedQPTripleCube L U L F+chargedQPTripleCube L L U F)=_ at he
  rw [he]
  let Q : MvPolynomial (Fin (2+3*h+1)) ℂ :=
    chargedQPProjectOnList A B C (fun u=>chargedQPTrimerContraction L U T u A B C (z 0)) l
      (chargedQPWeight (2+3*h+1) (W*(X-Polynomial.C (z 0))^6)*chargedVandermonde^2)
  change chargedQPAllTrimerReadout h (Fin.tail z) (MvPolynomial.C (132*(W.eval (z 0))^3)*Q)=
    MvPolynomial.C (132*(W.eval (z 0))^3)*chargedQPAllTrimerReadout h (Fin.tail z) Q
  exact chargedQPAllTrimerReadout_Cmul h (Fin.tail z) (132*(W.eval (z 0))^3) Q

end FQHEResearch
